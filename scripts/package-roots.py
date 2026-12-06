"""Validate the Lake project boundary and list pinned olean directories."""
import json
import tomllib
from pathlib import Path

config = tomllib.loads(Path("lakefile.toml").read_text())
for key, allowed in [("lean_lib", "FMS"), ("require", "mathlib")]:
    for entry in config.get(key, []):
        if entry["name"] != allowed:
            raise SystemExit(f"unexpected {key} {entry['name']} (allowed: {allowed})")

manifest = json.loads(Path("lake-manifest.json").read_text())
for pkg in manifest["packages"]:
    if pkg["type"] == "git" and pkg["rev"]:
        root = Path(manifest["packagesDir"]) / pkg["name"]
        print((root / (pkg.get("subDir") or "") / ".lake/build/lib/lean").resolve())
