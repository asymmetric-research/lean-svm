#!/usr/bin/env python3
"""Mainnet status of feature gates, by Firedancer name.

usage: feature_status.py <firedancer checkout> [name-substring ...]

Reads the snapshot in data/mainnet_features.json (see
fetch_mainnet_features.py) and Firedancer's feature_map.json.
"""
import json, os, sys

def main():
    fd = sys.argv[1]
    pats = sys.argv[2:]
    here = os.path.dirname(os.path.abspath(__file__))
    snap = json.load(open(os.path.join(here, "..", "data", "mainnet_features.json")))
    fmap = json.load(open(os.path.join(fd, "src/flamenco/features/feature_map.json")))
    for f in fmap:
        name = f["name"]
        if pats and not any(p in name for p in pats):
            continue
        key = f["pubkey"]
        v = snap["features"].get(key)
        if v is None:
            status = "no feature account"
        elif v == "pending":
            status = "pending (account exists, activates at an epoch boundary)"
        else:
            status = f"active since slot {v}"
        print(f"{name}: {status}")

if __name__ == "__main__":
    main()
