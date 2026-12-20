"""Measurements for the paper: per-lemma attempts, tokens, Lean feedback rounds."""
import json, sys, collections, pathlib
R = pathlib.Path(__file__).resolve().parent
rows = [json.loads(x) for x in open(R/"transcript.jsonl", encoding="utf-8")]
L = json.load(open(R/"lemmas.json", encoding="utf-8"))
order = {l["name"]: i for i, l in enumerate(L)}
by = collections.defaultdict(list)
for r in rows: by[r["lemma"]].append(r)
print(f"{'lemma':34} {'att':>4} {'ok':>3} {'hint_words':>10}")
tot = att = 0
for l in L:
    n = l["name"]; a = by.get(n, [])
    ok = any(x["ok"] for x in a)
    # attempts up to and including the first success
    k = next((i+1 for i, x in enumerate(a) if x["ok"]), len(a))
    print(f"{n:34} {k:4d} {('yes' if ok else 'NO'):>3} {len(l['hint'].split()):10d}")
    tot += ok; att += k
print(f"total lemmas {len(L)}, proved {tot}, attempts to first success {att}, all logged attempts {len(rows)}")
