"""Reject a mismatch in a dependency revision or its tracked source files."""
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
manifest = json.loads((root / "lake-manifest.json").read_text())
for package in manifest["packages"]:
    path = root / manifest["packagesDir"] / package["name"]
    revision = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=path, text=True
    ).strip()
    if revision != package["rev"]:
        raise SystemExit(f"Unexpected dependency revision for {package['name']}")
    subprocess.run(["git", "diff", "--quiet", "HEAD"], cwd=path, check=True)
    print(package["name"], revision)
