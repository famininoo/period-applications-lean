"""Transparent projection onto a subset of the pinned upstream declarations.

Remove three named unused lemmas and split the proof of a private lemma
in Geo.Katz.Fiber using heterogeneous equality. The PPProjective variant
factors openView via Piece.view at general sheaf coefficients. No interface is postulated.
The original files remain untouched. The replacement is modeled on the
diagram transport in OpenAI's IteratedPeriods/GaussManinFiltration.lean.
"""
from hashlib import sha256
from pathlib import Path

HEADER = b"/- Modified for bounded-memory proof checking. OpenAI math 0364b3e06d1c, Apache-2.0. See PATCHES.md. -/\n"

def replacement(file):
    data = (Path(__file__).parent/'proof_replacements'/file).read_bytes()
    return data.replace(b'\r\n', b'\n').removeprefix(HEADER)

CHART = "OAI.NumberTheory.Transcendence.Deep.Relative.ChartModel"
OMEGA = "OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmegaAction"
OMIT = {
    OMEGA: ((68,81,"trunc_preserves","dce8cb3cab5a20c62852261faac8714f545140ee2beffc032fa1f1e9b2c273f7"),
            (91,96,"snTruncate_zero","6e44b27eb8f98d0423721a7a84e4e1530cf95f7bddb2627eb4aa3b957295c11e")),
    CHART: (
        b"set_option maxHeartbeats 700000 in\n"
        b"lemma toBundle_apply (x : D.H m) :\n"
        b"    D.toBundle b x = (D.pullBundle b).hcell S.markCell S.r x :=\n"
        b"  wrapped_apply D.over b S.markCell S.r x\n"
    )
}

FIBER = "OAI.NumberTheory.Transcendence.Geo.Katz.Fiber"
PROJECTIVE = "OAI.NumberTheory.Transcendence.Deep.Absolute.PPProjective"
VARIANTS = {
    "OAI.NumberTheory.Transcendence.Deep.Absolute.UnitComparison": (
        "UnitComparison", "0c95b5aa15ec94fc112c24c6f2c35eed81c13e1abbc32165d462cba7babaae58",
        "7a39afdc7ff489dd4a1d0845949a31cae7576a23868109c716400f65e06481b2"),
    "OAI.NumberTheory.Transcendence.Geo.Deligne.MixedLog": (
        "MixedLog", "45eb4e7f0f71b19118a0cf44728a674f3207ce91c8b2606640c9b34a62079a31",
        "6d35595aa3fe428c2c1e3a83b32d97f204b5e9daabdbf1c6a3c17fd400464092"),
    "OAI.NumberTheory.Transcendence.Deep.Relative.Reflect": (
        "Reflect", "4bfb0d0223f51b3be8d672d2f21043976f2f4911991ebbcd150afeff37a7037c",
        "8c4f299111d0bcc92c39e34d977a1b17c87320f23643fa641a532f0c538cb6cd"),
    "OAI.NumberTheory.Transcendence.Deep.Frob.RelayEval": (
        "RelayEval", "12467cbc7a666591ee98416f6c8167a82ca58215200f7dd646e5323efed2e725",
        "189f0aa1b4b846a5b9b9db962db03aa9f0b1525e2fbdcc13c7a19a2f41d22136"),
}
CHANGED = set(OMIT) | {FIBER, PROJECTIVE} | set(VARIANTS)

def select(name, data):
    if name in VARIANTS:
        module, original, expected = VARIANTS[name]
        if sha256(data).hexdigest() != original:
            raise ValueError(f"Unexpected original {name}")
        result = replacement(module+'.lean.inc')
        result = result.replace(b'\r\n',b'\n')
        if sha256(result).hexdigest() != expected:
            raise ValueError(f"Unexpected contents for the {name} proof adaptation")
        return result
    if name == PROJECTIVE:
        if sha256(data).hexdigest() != '7c10e8e9a4ec6074e0f7bb91b0e8135fe8d738f0779e6c3edb1c1e2e57075c49':
            raise ValueError("Unexpected original PPProjective")
        result = replacement('PPProjective.lean.inc')
        result = result.replace(b'\r\n',b'\n')
        if sha256(result).hexdigest() != 'b5b1380c875f00970db10d2da4e3841241b2b4a71e14a05cd5e6493d1ca06262':
            raise ValueError("Unexpected PPProjective variant")
        return result
    if name == FIBER:
        if sha256(data).hexdigest() != '758de5dd6eb60984e4102713b5716e12f95ed27ae6fd896020b426b901c65249':
            raise ValueError("Unexpected original Geo.Katz.Fiber")
        a = data.index(b"set_option maxHeartbeats 800000 in\nprivate lemma bridge ")
        b = data.index(b"attribute [local irreducible] compare betti toHol", a)
        body = replacement('KatzFiber.lean.inc')
        body = body.replace(b'\r\n',b'\n').rstrip()
        statement = data[data.index(b'private lemma bridge ',a):data.index(b':= by',a)]
        if statement not in body:
            raise ValueError("Statement of bridge has changed")
        result = data[:a] + body + b'\n\n' + data[b:]
        if sha256(result).hexdigest() != '7147bdb3c8284bc2944467f4327ccae12b8cf9ea60b99cf83098d0d21c85657f':
            raise ValueError("Unexpected result of the proof refactoring")
        return result
    if name not in OMIT:
        return data
    if name == OMEGA:
        lines = data.splitlines(keepends=True)
        for a,b,lemma,digest in OMIT[name]:
            chunk = b"".join(lines[a-1:b])
            if sha256(chunk).hexdigest() != digest or ("lemma " + lemma).encode() not in chunk:
                raise ValueError(f"Projection failed at {name} lines {a}-{b}")
            lines[a-1:b] = [b"\n"] * (b-a+1)
        return b"".join(lines)
    text = OMIT[name]
    if data.count(text) != 1:
        raise ValueError(f"Projection does not match the unique source block of {name}")
    return data.replace(text, b"\n" * text.count(b"\n"))

def place(name, data, folder):
    if name not in CHANGED:
        return None
    result = select(name, data)
    target = Path(folder).joinpath(*name.split(".")).with_suffix(".lean")
    target.parent.mkdir(parents=True, exist_ok=True)
    if not target.exists() or target.read_bytes() != result:
        target.write_bytes(result)
    return sha256(result).hexdigest()
