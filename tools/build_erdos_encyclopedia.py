#!/usr/bin/env python3
"""Build a dated catalogue from explicitly supplied public snapshots.

Requires PyYAML. No network access: retain and inspect the input snapshots first.
The curated resource file is maintained separately and is never overwritten.
"""
import argparse
import json
import re
from collections import defaultdict
from pathlib import Path
from urllib.parse import quote

import yaml

ROOT = Path(__file__).resolve().parent.parent
OUT = ROOT / "encyclopedia"


def build(community_path, ledger_path, plasma_path, date, community_rev, plasma_rev):
    community = yaml.safe_load(Path(community_path).read_text(encoding="utf-8-sig"))
    ledger = json.loads(Path(ledger_path).read_text(encoding="utf-8-sig"))["items"]
    tree = json.loads(Path(plasma_path).read_text(encoding="utf-8-sig"))
    if tree.get("truncated") is not False:
        raise ValueError("Plasma tree is truncated or lacks completeness metadata")
    if len(community) < 1000 or len(ledger) < 1000:
        raise ValueError("A catalogue appears incomplete")
    by_number = {int(x["number"]): x for x in community}
    by_ledger = {int(x["id"]): x for x in ledger}
    if len(by_number) != len(community) or len(by_ledger) != len(ledger):
        raise ValueError("Duplicate problem numbers")
    pages, claims = {}, defaultdict(list)
    for item in tree["tree"]:
        path = item.get("path", "")
        m = re.fullmatch(r"wiki/problems/[^/]+/E(\d{4})/(.+)", path)
        if not m or item.get("type") != "blob":
            continue
        n, tail = int(m[1]), m[2]
        url = "https://github.com/plasma-ai/erdos/blob/" + plasma_rev + "/" + quote(path, safe="/")
        if tail == "_index.md":
            pages[n] = url
        elif tail.startswith("claims/") and tail.endswith(".md") and not tail.endswith("/_index.md"):
            claims[n].append(url)
    curated = json.loads((OUT / "resources.json").read_text(encoding="utf-8"))
    ledger_evidence_path = OUT / "ledger-evidence.json"
    ledger_evidence = json.loads(ledger_evidence_path.read_text(encoding="utf-8")) if ledger_evidence_path.exists() else {}
    numbers = sorted(set(by_number) | set(by_ledger))
    rows = []
    for n in numbers:
        c, l = by_number.get(n, {}), by_ledger.get(n, {})
        formal = c.get("formal_status") or {}
        rows.append({"number": n, "community_status": (c.get("status") or {}).get("state"),
                     "informal_status": (c.get("informal_status") or {}).get("state"),
                     "formal_status": formal.get("state"), "formal_url": formal.get("url"),
                     "statement_formalized": (c.get("formalized") or {}).get("state"),
                     "community_claim_count": (c.get("forum") or {}).get("proof_claims", 0),
                     "ledger_status": l.get("status"), "ledger_group": l.get("group"),
                     "topics": l.get("topics", []), "plasma_page": pages.get(n),
                     "plasma_claims": sorted(claims[n]), "resources": curated.get(str(n), []),
                     "ledger_detail": ledger_evidence.get(str(n))})
    metadata = {"snapshot_date": date, "community_revision": community_rev,
                "plasma_revision": plasma_rev, "community_count": len(community),
                "ledger_count": len(ledger), "number_count": len(numbers),
                "plasma_claim_records": sum(len(x["plasma_claims"]) for x in rows)}
    (OUT / "problems.json").write_text(json.dumps({"metadata": metadata, "problems": rows}, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    for start in range(1, max(numbers) + 1, 100):
        subset = [x for x in rows if start <= x["number"] < start + 100]
        if not subset:
            continue
        lines = [f"# Erdős problems {start}–{start + 99}", "", f"Snapshot: {date}. [Reading guide](README.md). Source labels and links are leads, not independent verification.", ""]
        for x in subset:
            n = x["number"]
            lines += [f"## [{n}](https://erdosledger.com/problems/{n})", "",
                      f"- Community: {x['community_status'] or 'unknown'}; informal: {x['informal_status'] or 'unknown'}; formal proof marker: {x['formal_status'] or 'unknown'}; statement formalized: {x['statement_formalized'] or 'unknown'}.",
                      f"- Ledger: {x['ledger_status'] or 'unknown'} ({x['ledger_group'] or 'unknown'}). Topics: {', '.join(x['topics']) or 'unknown'}.",
                      f"- [Community record](https://github.com/teorth/erdosproblems/blob/{community_rev}/data/problems.yaml) · [Ledger history and claims](https://erdosledger.com/problems/{n})" + (f" · [Plasma record]({x['plasma_page']})" if x['plasma_page'] else "") + f". Community forum claim count: {x['community_claim_count']}."]
            if x["formal_url"]:
                lines.append(f"- [Community-linked formal evidence]({x['formal_url']}) (scope and verification require checking).")
            if x["ledger_detail"]:
                detail = x["ledger_detail"]
                lines.append(f"- Ledger individual record checked {detail['checked']}: {detail['status'] or 'unknown'} ({detail['group'] or 'unknown'}).")
                for resource in detail["evidence"]:
                    lines.append(f"- [{resource['title']}]({resource['url']}) — {resource['kind']}; {resource['note']} (record checked {resource['date']}).")
            if x["plasma_claims"]:
                links = " · ".join(f"[record {i}]({u})" for i, u in enumerate(x["plasma_claims"], 1))
                lines.append(f"- Plasma claim records ({len(x['plasma_claims'])}): {links}. These include partial, disputed or rejected claims.")
            for resource in x["resources"]:
                lines.append(f"- [{resource['title']}]({resource['url']}) — {resource['kind']}; {resource['note']} (added {resource['date']}).")
            lines.append("")
        (OUT / f"{start:04d}-{start + 99:04d}.md").write_text("\n".join(lines), encoding="utf-8")
    print(json.dumps(metadata, ensure_ascii=False))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for option in ("community", "ledger", "plasma", "date", "community-rev", "plasma-rev"):
        p.add_argument("--" + option, required=True)
    a = p.parse_args()
    build(a.community, a.ledger, a.plasma, a.date, a.community_rev, a.plasma_rev)
