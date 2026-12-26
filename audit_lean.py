"""Run the Lean audit and require a complete, ordered dependency report."""
import hashlib
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parent / "lean"
MODULES = {
    "KFreeUpperBounds": 44,
    "CertsM03M04": 34,
    "Remainder": 3,
    "GowersHigherOrder": 68,
    "FiniteFieldF5": 73,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
STATEMENTS_SHA256 = "a3917f9d535f278d2f7bec67cbec01d782557f8b8f35de4c13efbf2cc854fc79"


def check_statements(source):
    """Pin the reviewed types as well as the number of elaboration tests."""
    if len(re.findall(r"^example ", source, re.M)) != 32 or (
            hashlib.sha256(source.encode("utf8")).hexdigest() != STATEMENTS_SHA256):
        raise ValueError("Review changes to the 32 statement tests before updating the digest")


def targets():
    names = []
    for module, count in MODULES.items():
        src = (ROOT / (module + ".lean")).read_text("utf8")
        # Project convention: top-level, named theorems in a single namespace.
        local = re.findall(r"^theorem ([A-Za-z0-9_']+)\b", src, re.M)
        if len(local) != count or len(set(local)) != count:
            raise ValueError(f"Check the theorem inventory in {module}")
        namespace = "KFreeUpperBounds" if module == "Remainder" else module
        names.extend(namespace + "." + n for n in local)
    return names


def audit_log(log, names):
    reports = []
    for line in log.splitlines():
        if not line.strip():
            continue
        found = re.fullmatch(
            r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])",
            line.strip())
        if found is None:
            raise ValueError(f"Unexpected Lean output: {line}")
        name, deps = found.groups()
        if deps and not set(deps.split(", ")) <= ALLOWED:
            raise ValueError(f"Unapproved axiom for {name}: {deps}")
        reports.append(name)
    if not names or reports != names:
        raise ValueError(f"Missing, duplicated or reordered reports ({len(reports)}/{len(names)})")


def main():
    check_statements((ROOT / "Statements.lean").read_text("utf8"))
    names = targets()
    expected = "".join(f"import {m}\n" for m in MODULES) + "\n" + "".join(
        f"#print axioms {n}\n" for n in names)
    if (ROOT / "VerifyAxioms.lean").read_text("utf8") != expected:
        raise ValueError("VerifyAxioms.lean must report every named theorem in source order")
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "Statements.lean"],
                   cwd=ROOT, check=True)
    p = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "VerifyAxioms.lean"],
                       cwd=ROOT, capture_output=True, encoding="utf8")
    print(p.stdout, end="")
    if p.stderr.strip():
        raise RuntimeError(p.stderr)
    p.check_returncode()
    audit_log(p.stdout, names)
    print(f"Verified {len(names)} named theorem reports.")


if __name__ == "__main__":
    main()
