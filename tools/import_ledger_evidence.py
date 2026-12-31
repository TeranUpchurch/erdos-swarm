#!/usr/bin/env python3
"""Merge locally retrieved Ledger detail records into the attributed evidence index."""
import argparse
import json
from pathlib import Path
from urllib.parse import urlsplit

ROOT = Path(__file__).resolve().parent.parent
OUTPUT = ROOT / "encyclopedia" / "ledger-evidence.json"


def safe(text):
    return " ".join(str(text or "").split()).replace("[", "(").replace("]", ")")


def valid_url(url):
    try:
        u = urlsplit(url)
        return u.scheme == "https" and bool(u.hostname) and not any(c.isspace() for c in url)
    except ValueError:
        return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("detail_dir", type=Path)
    parser.add_argument("--date", required=True)
    args = parser.parse_args()
    data = json.loads(OUTPUT.read_text(encoding="utf-8")) if OUTPUT.exists() else {}
    count = 0
    for path in sorted(args.detail_dir.glob("*.json")):
        detail = json.loads(path.read_text(encoding="utf-8-sig"))
        number = str(int(detail["id"]))
        if path.stem != number:
            raise ValueError(f"{path}: filename and problem id do not match")
        evidence = []
        for claim in detail.get("claims") or []:
            title = safe(claim.get("title")) or "Untitled claim"
            authors = ", ".join(safe(x) for x in claim.get("authors") or []) or "not specified"
            note = (f"Ledger claim: {safe(claim.get('status')) or 'unknown'}; "
                    f"outcome {safe(claim.get('claim')) or 'unknown'}; scope {safe(claim.get('scope')) or 'unknown'}; "
                    f"authors {authors}; published {safe(claim.get('published')) or 'unknown'}; "
                    "not independently reviewed here")
            for link in claim.get("links") or []:
                url = link.get("url") or ""
                kind = safe(link.get("kind")) or "link"
                if kind in {"paper", "preprint", "formalization", "proof", "code"} and valid_url(url):
                    evidence.append({"title": title, "url": url, "kind": f"Ledger {kind}", "note": note, "date": args.date})
        for report in detail.get("reports") or []:
            url = report.get("url") or ""
            if valid_url(url):
                evidence.append({"title": safe(report.get("part")) or "Ledger research report", "url": url,
                                 "kind": "Ledger report link",
                                 "note": f"Ledger state {safe(report.get('state')) or 'unknown'}; "
                                         f"reported by {safe(report.get('people')) or 'not specified'}; "
                                         f"dated {safe(report.get('date')) or 'unknown'}; scope and review require checking",
                                 "date": args.date})
        data[number] = {"checked": args.date, "status": safe(detail.get("status")) or None,
                        "group": safe(detail.get("group")) or None, "evidence": evidence}
        count += 1
    OUTPUT.write_text(json.dumps(data, ensure_ascii=False, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Imported {count} detailed Ledger records; index now has {len(data)} records")


if __name__ == "__main__":
    main()
