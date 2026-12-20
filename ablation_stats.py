"""Aggregate the repeated hint/no-hint ablation runs. Writes paper/ablation_table.tex."""
import json, pathlib, re, collections
R = pathlib.Path(__file__).resolve().parent
L = [l["name"] for l in json.load(open(R/"lemmas.json", encoding="utf-8"))]
runs = collections.defaultdict(dict)   # cond -> rep -> {lemma: (ok, attempts)}
for f in sorted(R.glob("transcript_abl_*.jsonl")):
    tag = f.stem.replace("transcript_abl_", "")
    cond, rep = tag.rsplit("_r", 1)
    rows = [json.loads(x) for x in open(f, encoding="utf-8")]
    per = collections.defaultdict(list)
    for r in rows: per[r["lemma"]].append(r)
    cov = {n: a for n, a in per.items()}
    if len(cov) < len(L):
        print(f"skipping incomplete run {tag}: {len(cov)}/{len(L)} lemmas attempted")
        continue
    runs[cond][rep] = {n: (any(x["ok"] for x in a),
                           next((i+1 for i, x in enumerate(a) if x["ok"]), None)) for n, a in per.items()}
conds = sorted(runs)
print("runs found:", {c: sorted(runs[c]) for c in conds})
tab = ["\\begin{tabular}{l" + "c"*sum(len(runs[c]) for c in conds) + "}", "\\toprule",
       "lemma & " + " & ".join(f"{c}/{r}" for c in conds for r in sorted(runs[c])) + " \\\\", "\\midrule"]
for n in L:
    cells = []
    for c in conds:
        for rep in sorted(runs[c]):
            d = runs[c][rep].get(n)
            cells.append("--" if d is None else (str(d[1]) if d[0] else "$\\times$"))
    tab.append(f"\\texttt{{{n.replace('_', chr(92)+'_')}}} & " + " & ".join(cells) + " \\\\")
tab += ["\\midrule", "proved & " + " & ".join(
    str(sum(1 for n in L if runs[c][rep].get(n, (False,))[0])) for c in conds for rep in sorted(runs[c])) + " \\\\",
    "\\bottomrule", "\\end{tabular}"]
(R/"paper"/"ablation_table.tex").write_text("\n".join(tab), encoding="utf-8")
summary = {}
for c in conds:
    per_rep = [sum(1 for n in L if runs[c][rep].get(n, (False,))[0]) for rep in sorted(runs[c])]
    union = sum(1 for n in L if any(runs[c][rep].get(n, (False,))[0] for rep in runs[c]))
    always = sum(1 for n in L if all(runs[c][rep].get(n, (False,))[0] for rep in runs[c]))
    summary[c] = dict(reps=len(per_rep), per_rep=per_rep, mean=round(sum(per_rep)/len(per_rep), 1),
                      union=union, always=always, total=len(L))
print(json.dumps(summary, indent=1))
(R/"ablation_summary.json").write_text(json.dumps(summary, indent=1), encoding="utf-8")
