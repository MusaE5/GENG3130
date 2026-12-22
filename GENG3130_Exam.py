#!/usr/bin/env python3
"""GENG 3130 | Engineering Economics • final edition
Python 3.9+   python GENG3130_Exam.py          GUI (Tk), automatic terminal fallback
              python GENG3130_Exam.py --cli    keyboard-only version
              python GENG3130_Exam.py --test   offline checks, no GUI required
Built from the supplied midterm calculator. No downloads, model, server or data files.
F1 opens the guide. Enter rates as percentages. Use spaces between list values.
"""
import ast
import math
import operator
import re
import sys
import string
import textwrap
from dataclasses import dataclass

TBL, MISS = [False], [False]
PRINT_RATES = (0.5,1,1.5,*range(2,16),20,25,30,40,50)

def table_ok(i,n):
    p=round(i*100,9)
    last=100 if p<10 else 75 if p==10 else 55 if p<=15 else 35
    return p in PRINT_RATES and 1<=n<=last and n==int(n) and (n<=35 or n%5==0)

def _t(v,i,n):
    if TBL[0] and n!=0:
        if table_ok(i,n):
            return round(v,5) if abs(v)<1 else float(format(v,'.5g'))
        MISS[0]=True
    return v

def FP(i,n): return _t((1+i)**n,i,n)
def PF(i,n): return _t((1+i)**(-n),i,n)
def AF(i,n): return _t(1/n if not i else i/math.expm1(n*math.log1p(i)),i,n)
def FA(i,n): return _t(n if not i else math.expm1(n*math.log1p(i))/i,i,n)
def PA(i,n): return _t(n if not i else -math.expm1(-n*math.log1p(i))/i,i,n)
def AP(i,n): return _t(1/n if not i else -i/math.expm1(-n*math.log1p(i)),i,n)
def AG(i,n):
    z=(n-1)/2-(n*n-1)*i/12 if abs(n*i)<1e-7 else 1/i-n/math.expm1(n*math.log1p(i))
    return _t(z,i,n)
def FPz(i,n): return FP(i,n) if n else 1.
def PFz(i,n): return PF(i,n) if n else 1.
def mv(i,n): return FPz(i,n) if n>=0 else PF(i,-n)
def I0(i,g): return (i-g)/(1+g)
def PAg(i,g,n): return PA(I0(i,g),n)/(1+g)

def require(ok,msg):
    if not ok: raise InputError(msg)

def whole(x,limit=600,low=1):
    require(x is not None and low<=x<=limit and x==int(x),f'Use a whole number from {low} to {limit}.')
    return int(x)

def changes(cf):
    signs=[x>0 for x in cf if x]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

def positive_roots(coeff):
    """Distinct x>0 roots of descending coefficients. Derivative roots split
    the axis into monotone pieces and expose even-multiplicity roots.
    For x>1 evaluate P(x)/x^degree to avoid large powers.
    """
    c=list(coeff)
    while c and c[-1]==0: c.pop()
    while c and c[0]==0: c.pop(0)
    k=changes(c)
    if not k: return []
    size=max(map(abs,c))
    c=[x/size for x in c]
    n=len(c)-1
    if n==1: return [-c[1]/c[0]]
    require(k==1 or n<=180,'Use up to 180 periods for non-simple IRR. For longer series use the PW or payback tools.')
    def value(x,check=False):
        v=weight=0.
        z=1/x if x>1 else x
        for a in (reversed(c) if x>1 else c):
            v=v*z+a
            if check: weight=weight*z+abs(a)
        if check and abs(v)<=3e-13*weight: return 0.
        return v
    top=1+max(map(abs,c[1:]))/abs(c[0])
    critical=positive_roots([a*(n-j) for j,a in enumerate(c[:-1])]) if k>1 else []
    cuts=[0.]+[t for t in critical if 0<t<top]+[top]
    roots=[]
    fa=c[-1]
    for a,b in zip(cuts,cuts[1:]):
        fb=value(b,True)
        if fb==0: roots.append(b)
        elif fa and (fa<0)!=(fb<0):
            lo,hi=a,b
            for _ in range(180):
                mid=(lo+hi)/2
                z=value(mid)
                if not z or mid==lo or mid==hi: break
                if (z<0)==(fa<0): lo=mid
                else: hi=mid
            roots.append(mid)
        fa=fb
    return roots

def all_rates(cf):
    return [0. if abs(x-1)<1e-12 else x-1 for x in positive_roots(cf) if x>0]

def rates_text(rs):
    return ', '.join(pc(r,5) for r in rs) or 'No isolated IRR above -100%'

def err_rates(cf,marr):
    """Positive balances earn MARR, negative balances accrue at precise ERR.
    Approximate ERR compounds each negative flow separately at the unknown rate.
    Both terminal residuals are nonincreasing in x=1+ERR for x>0.
    """
    def precise(x):
        b=cf[0]
        for flow in cf[1:]:
            b=b*(1+marr if b>=0 else x)+flow
        return b
    def approx(x):
        plus=minus=0.
        for f in cf:
            plus=plus*(1+marr)+max(0.,f)
            minus=minus*x+min(0.,f)
        return plus+minus
    def solve(f):
        if not f(0)>0: return None
        lo,hi=0.,1.
        for _ in range(80):
            if f(hi)<=0: break
            hi*=2
        else: return None
        for _ in range(95):
            m=(lo+hi)/2
            if f(m)>0: lo=m
            else: hi=m
        return (lo+hi)/2-1
    return solve(precise),solve(approx)

def clean(s):
    return str(s).strip().replace('−','-').replace('–','-').replace('×','*').replace('÷','/').replace('％','%')

def tokens(s):
    # Spaced lists may include groups like $50,000. A naked 1,000 is
    # interpreted as one amount. For two numbers always use a space.
    s=clean(s)
    return [p for p in re.split(r'[;\s]+',s.replace(', ', ' ')) if p]

def scalar(s):
    s=clean(s)
    if ',' in s:
        require(re.fullmatch(r'[+$-]*\d{1,3}(,\d{3})+(\.\d+)?%?',s),'Use spaces between numbers. Check comma grouping.')
    return parse_num(s)

def series(s):
    ans=[]
    for item in tokens(s):
        mt=re.fullmatch(r'(.+?)[xX](\d+)(?:~(.+))?',item)
        if mt:
            a,n,g=scalar(mt[1]),whole(int(mt[2]),2000),scalar(mt[3] or '0')
            ans.extend(a+j*g for j in range(n))
        else:
            ans.append(scalar(item))
        require(len(ans)<=2001,'Limit the list to 2,001 values.')
    return ans

_OPS = {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
        ast.Div: operator.truediv, ast.Pow: operator.pow,
        ast.USub: operator.neg, ast.UAdd: operator.pos}


def _ev(n):
    if isinstance(n, ast.Expression):
        return _ev(n.body)
    if isinstance(n, ast.Constant) and isinstance(n.value, (int, float)):
        return float(n.value)
    if isinstance(n, ast.BinOp) and type(n.op) in _OPS:
        a,b=_ev(n.left),_ev(n.right)
        if isinstance(n.op,ast.Pow) and (abs(b)>100000 or (a<0 and not b.is_integer())): raise ValueError("Power out of range")
        return _OPS[type(n.op)](a,b)
    if isinstance(n, ast.UnaryOp) and type(n.op) in _OPS:
        return _OPS[type(n.op)](_ev(n.operand))
    raise ValueError("bad expression")


def parse_num(s):
    s = s.strip().replace("$", "").replace("%", "").replace("^", "**").replace(",", "")
    if not s:
        raise ValueError("empty")
    if len(s)>200 or not re.fullmatch(r"[0-9eE+*/.() 	-]+",s):
        raise ValueError("Use numbers or arithmetic only.")
    v = float(_ev(ast.parse(s, mode="eval")))
    if not math.isfinite(v) or abs(v)>1e100: raise ValueError("Out of range")
    return v


def parse_list(s):
    return series(s)


# =====================================================================
#  OUTPUT HELPERS
# =====================================================================
class Shown(str):
    """Keep the unrounded number when a formatted result enters the matcher."""
    def __new__(cls,txt,raw):
        v=str.__new__(cls,txt)
        v.raw=raw
        return v

def money(x): return Shown(("-$%s" % format(abs(x), ",.2f")) if x<0 else "$"+format(x,",.2f"),x)
def fac(x): return Shown("%.5f" % x,x)
def pc(x, d=4): return Shown("%.*f%%" % (d, x * 100),100*x)
def num(x, d=4): return Shown(format(x, ",.%df" % d),x)


class InputError(Exception):
    """Raised by a calculator to show a plain-English message instead of a generic one."""


class Out:
    def __init__(self, style, label="", value=""):
        self.style, self.label, self.value = style, label, value
        self.tv = None      # the same answer computed the OTHER way (filled in automatically)
        self.tlabel = ""    # "with table factors" or "with equations"


def K(label, value): return Out("key", label, value)
def O(label, value): return Out("norm", label, value)
def N(text): return Out("note", text)
def H(text): return Out("head", text)


class Field:
    """kind: num | pct | list | plist | choice"""

    def __init__(self, key, label, default="", kind="num", opts=None, hint="", wide=False, cont=False):
        self.key, self.label, self.default = key, label, default
        self.kind, self.opts, self.hint = kind, opts or [], hint
        self.wide, self.cont = wide, cont   # wide = full-width box; cont = convert with e^r-1 in continuous mode


class Calc:
    def __init__(self, cat, title, desc, fields, fn, formula="", note="", active=None, kw="", notable=False,
                 contbtn=False):
        self.cat, self.title, self.desc = cat, title, desc
        self.fields, self.fn = fields, fn
        self.formula, self.note, self.active, self.kw = formula, note, active, kw
        self.notable = notable   # True = skip the automatic equation-vs-table second pass
        self.contbtn = contbtn   # True = show the "Continuous compounding" button on this screen only


CALCS = []


def reg(*a, **k):
    CALCS.append(Calc(*a, **k))


# =====================================================================
#  CALCULATORS
# =====================================================================
# ---------- Factors ----------
def c_factors(v):
    i, n, g = v["i"], v["N"], v["g"]
    z = I0(i, g)
    return [
        H("Single payment"),
        O("Compound Amount  (F/P, i, N)", fac(FP(i, n))),
        O("Present Worth  (P/F, i, N)", fac(PF(i, n))),
        H("Annuity"),
        O("Sinking Fund  (A/F, i, N)", fac(AF(i, n))),
        O("Uniform Series Compound Amount  (F/A, i, N)", fac(FA(i, n))),
        O("Capital Recovery  (A/P, i, N)", fac(AP(i, n))),
        O("Series Present Worth  (P/A, i, N)", fac(PA(i, n))),
        H("Arithmetic gradient"),
        O("Gradient to Annuity  (A/G, i, N)", fac(AG(i, n))),
        O("Gradient to Present  (P/G) = (A/G)(P/A)", fac(AG(i, n) * PA(i, n))),
        O("Gradient to Future  (F/G) = (A/G)(F/A)", fac(AG(i, n) * FA(i, n))),
        H("Geometric gradient (uses g)"),
        O("Growth-adjusted rate  i° = (1+i)/(1+g) - 1", pc(z, 5)),
        O("Geometric to Present  (P/A, g, i, N)", fac(PAg(i, g, n))),
        N("Textbook check (i = 8%, N = 10):  F/P = 2.1589, P/A = 6.7101, A/G = 3.8713."),
    ], None


reg("Basics", "Interest Factors", "Every factor for ANY i and N (replaces the tables)",
    [Field("i", "Interest rate per period, i (%)", "8", "pct"),
     Field("N", "Number of periods, N", "10"),
     Field("g", "Growth rate g (%) (geometric only)", "3", "pct")],
    c_factors,
    "(F/P)=(1+i)^N   (P/F)=1/(1+i)^N   (A/F)=i/((1+i)^N-1)   (F/A)=((1+i)^N-1)/i\n"
    "(A/P)=i(1+i)^N/((1+i)^N-1)   (P/A)=((1+i)^N-1)/(i(1+i)^N)   (A/G)=1/i-N/((1+i)^N-1)\n"
    "i°=(1+i)/(1+g)-1   (P/A,g,i,N)=(P/A,i°,N)/(1+g)",
    kw="table factor fp pf af fa ap pa ag")


# ---------- Single payment ----------
def a_single(v):
    return {"F": {"P", "i", "N"}, "P": {"F", "i", "N"}, "i": {"P", "F", "N"}, "N": {"P", "F", "i"}}[v["solve"][0]]


def c_single(v):
    s = v["solve"][0]
    P, F, i, n = v["P"], v["F"], v["i"], v["N"]
    if s == "F":
        r = P * FP(i, n)
        return [K("Future amount  F = P(1+i)^N", money(r)), O("(F/P, i, N)", fac(FP(i, n))),
                O("Interest earned  F - P", money(r - P))], None
    if s == "P":
        r = F * PF(i, n)
        return [K("Present amount  P = F/(1+i)^N", money(r)), O("(P/F, i, N)", fac(PF(i, n)))], None
    if s == "i":
        r = (F / P) ** (1.0 / n) - 1
        return [K("Interest rate per period  i = (F/P)^(1/N) - 1", pc(r))], None
    ex = math.log(F / P) / math.log(1 + i)
    return [K("Number of periods  N = ln(F/P)/ln(1+i)", num(ex)),
            O("Whole periods needed (round up)", "%d" % math.ceil(ex - 1e-12))], None


reg("Basics", "Single Payment: F, P, i or N", "One cash flow now and one later; solve for any one",
    [Field("solve", "Solve for", opts=["F (future)", "P (present)", "i (rate)", "N (periods)"], kind="choice"),
     Field("P", "Present amount, P ($)", "2000"), Field("F", "Future amount, F ($)", "4287.18"),
     Field("i", "Interest rate per period, i (%)", "10", "pct"), Field("N", "Number of periods, N", "8")],
    c_single,
    "F = P(1+i)^N     P = F/(1+i)^N     i = (F/P)^(1/N) - 1     N = ln(F/P) / ln(1+i)",
    "Slide checks: P=2000, 10%, N=8 -> F=4,287.18 | F=100,000 at 8%, N=10 -> P=46,319 | P=10, F=20, N=5 -> i=14.87% | "
    "P=6000, F=12000, 20% -> N=3.80 years.",
    active=a_single, kw="compound discount lump sum")


def c_simple(v):
    P, i, n = v["P"], v["i"], v["N"]
    s, c = P * (1 + i * n), P * (1 + i) ** n
    return [K("Simple interest   F = P(1 + iN)", money(s)), K("Compound interest   F = P(1+i)^N", money(c)),
            O("Difference", money(c - s))], None


reg("Basics", "Simple vs Compound Interest", "Compare the two for the same P, i and N",
    [Field("P", "Principal, P ($)", "100"), Field("i", "Interest rate per period, i (%)", "10", "pct"),
     Field("N", "Number of periods, N", "3")],
    c_simple, "Simple: F = P(1 + iN)      Compound: F = P(1+i)^N",
    "Slide check: $100, 10%, 3 years -> simple $130.00, compound $133.10.")


# ---------- Annuity ----------
def a_annuity(v):
    return {"F": {"A", "i", "N"}, "P": {"A", "i", "N"}, "AF": {"F", "i", "N"}, "AP": {"P", "i", "N"}}[
        {"F given A": "F", "P given A": "P", "A given F": "AF", "A given P": "AP"}[v["solve"]]]


def c_annuity(v):
    s = v["solve"]
    A, F, P, i, n = v["A"], v["F"], v["P"], v["i"], v["N"]
    if s == "F given A":
        return [K("Future worth at end of N   F = A(F/A,i,N)", money(A * FA(i, n))),
                O("Present worth at t=0   P = A(P/A,i,N)", money(A * PA(i, n))),
                O("(F/A, i, N)", fac(FA(i, n))), O("(P/A, i, N)", fac(PA(i, n)))], None
    if s == "P given A":
        return [K("Present worth at t=0   P = A(P/A,i,N)", money(A * PA(i, n))),
                O("Future worth at end of N   F = A(F/A,i,N)", money(A * FA(i, n))),
                O("(P/A, i, N)", fac(PA(i, n)))], None
    if s == "A given F":
        return [K("Payment each period   A = F(A/F,i,N)", money(F * AF(i, n))), O("(A/F, i, N)", fac(AF(i, n)))], None
    return [K("Payment each period   A = P(A/P,i,N)", money(P * AP(i, n))), O("(A/P, i, N)", fac(AP(i, n)))], None


reg("Basics", "Annuity: A, F or P", "Equal payments at the END of each period (first at t=1)",
    [Field("solve", "Solve for", opts=["F given A", "P given A", "A given F", "A given P"], kind="choice"),
     Field("A", "Payment each period, A ($)", "3000"), Field("F", "Future amount, F ($)", "50000"),
     Field("P", "Present amount, P ($)", "250000"),
     Field("i", "Interest rate per period, i (%)", "7", "pct"), Field("N", "Number of payments, N", "10")],
    c_annuity,
    "F = A(F/A,i,N)     P = A(P/A,i,N)     A = F(A/F,i,N)     A = P(A/P,i,N)\n"
    "First payment is at the END of period 1. A payment at t=0 is NOT part of the annuity.",
    "Slide checks: A=3000, 7%, N=10 -> F=41,449 | F=50,000, 10%, N=5 -> A=8,189.87 | P=250,000, 8%, N=6 -> A=54,079 "
    "(slide 54,080 uses rounded table).",
    active=a_annuity, kw="loan payment sinking fund capital recovery")


def c_nonstd(v):
    A, i, s, e, T = v["A"], v["i"], v["s"], v["e"], v["T"]
    require(e>=s and s>=0,"Check the first and last payment periods.")
    n = e - s + 1
    at = A * PA(i, n)
    pw0 = at * (1 + i) ** (-(s - 1))
    return [O("Number of payments  n = e - s + 1", "%g" % n),
            O("Value at t = s-1   A(P/A,i,n)", money(at)),
            K("Present worth at t = 0", money(pw0)),
            K("Equivalent value at time T", money(pw0 * (1 + i) ** T)),
            O("Future worth at t = e (last payment)   A(F/A,i,n)", money(A * FA(i, n)))], None


reg("Basics", "Annuity Not Starting at t=1", "Payments from period s to period e; value at any time",
    [Field("A", "Payment each period, A ($)", "1500"), Field("i", "Interest rate per period, i (%)", "5", "pct"),
     Field("s", "First payment at period, s", "7"), Field("e", "Last payment at period, e", "10"),
     Field("T", "Time T for equivalent value", "0", hint="T = 0 gives present worth")],
    c_nonstd,
    "P(s-1) = A(P/A,i,n)  then  P0 = P(s-1) (P/F,i,s-1)   ->  move to any time T with (F/P,i,T)",
    "Slide check: A=1500 for t=7..10 at 5% -> PW = 3,969.14 (add 1000 for t=1..6 -> total 9,044.84).",
    kw="delayed deferred")


def c_uneven(v):
    i, T, cf = v["i"], v["T"], v["cf"]
    if not cf:
        raise InputError("Enter a timeline with at least one value.")
    n = len(cf) - 1
    valT = sum(c * mv(i, T - t) for t, c in enumerate(cf))
    pw = sum(c * PFz(i, t) for t, c in enumerate(cf))
    r = all_rates(cf)
    outs = [K("Equivalent value at time T", money(valT)), K("Present worth at t = 0", money(pw)),
            O("Future worth at t = %d (last flow)" % n, money(pw * FPz(i, n))),
            O("Equivalent uniform amount over t=1..%d" % n, money(pw * AP(i, n)) if n > 0 else "n/a"),
            O("IRR of this stream (PW = 0)", rates_text(r))]
    rows = [[str(t), "%.2f" % c, "%.5f" % mv(i, T - t), "%.2f" % (c * mv(i, T - t))] for t, c in enumerate(cf)]
    return outs, (["t", "Cash flow", "(F/P or P/F) to T", "Value at T"], rows), CFDiagram(cf, mark=int(round(T)))


reg("Basics", "Uneven Cash Flows (any time)", "List the flow at t=0,1,2...; get value at any time T",
    [Field("i", "Interest rate per period, i (%)", "10", "pct"),
     Field("T", "Time T for equivalent value", "3"),
     Field("cf", "Cash flows at t=0,1,2,... (list)", "100, 80, 120, 150, 200, 100", "list",
           hint="Put 0 for periods with no flow. + = receipt, - = cost")],
    c_uneven, "V(T) = sum of CF(t) x (1+i)^(T-t)       (compounding forward if t < T, discounting if t > T)",
    "Slide check (Practice Problem 1): the default flows at 10%, T=3 -> $776.36. "
    "Module 4 'extreme MARR' example: -100000, 50000, 50000 at 5%, T=0 -> -7,029.", kw="equivalent irr")


# ---------- Gradients ----------
def c_arith(v):
    i, n, A1, G, d, k, T, C0 = v["i"], v["N"], v["A1"], v["G"], v["dir"], v["k"], v["T"], v["C0"]
    sgn = 1 if d == "Increasing" else -1
    ag = AG(i, n)
    At = A1 + sgn * G * ag
    at_k = At * PA(i, n)
    pw = at_k * PFz(i, k)
    vT = pw * FPz(i, T)
    outs = [O("(A/G, i, N)", fac(ag)), O("G x (A/G, i, N)", money(G * ag)),
            K("Equivalent uniform series  A_total", money(At)),
            O("Value at t = k  (one period before 1st flow)", money(at_k)),
            K("Present worth at t = 0  (series only)", money(pw)),
            O("Future worth at t = k+N  (last flow)", money(At * FA(i, n))),
            O("Value of series at time T", money(vT)),
            K("Value at T including the t=0 flow", money(vT + C0 * FPz(i, T))),
            O("Present worth at t=0 including t=0 flow", money(pw + C0))]
    if abs(v["div"] - 1) > 1e-12 and v["div"] != 0:
        outs.append(K("Present worth per share / ticket  (PW / %s)" % num(v["div"], 0), money((pw + C0) / v["div"])))
    return outs, None


reg("Gradients", "Arithmetic Gradient  A' +/- G", "A_total, PW, FW, value at time T (2023 midterm style)",
    [Field("i", "Interest rate per period, i (%)", "3", "pct"),
     Field("N", "Number of flows in the series, N", "16", hint="Count every flow in the series, including the first"),
     Field("A1", "First flow of the series, A' ($)", "10000"), Field("G", "Gradient, G ($) (positive)", "500"),
     Field("dir", "Direction", opts=["Decreasing", "Increasing"], kind="choice"),
     Field("k", "Delay k (first flow at t = k+1)", "1", hint="Series from t=1 -> k=0; from t=2 -> k=1; from t=3 -> k=2"),
     Field("T", "Time T for equivalent value", "20", hint="T = 0 gives present worth"),
     Field("C0", "Extra flow at t=0 ($) (cost negative)", "-8000"),
     Field("div", "Divide PW by (tickets, shares...) (1 = skip)", "1")],
    c_arith,
    "A_total = A' + G(A/G,i,N)  (increasing)   or   A' - G(A/G,i,N)  (decreasing)\n"
    "P(t=k) = A_total (P/A,i,N)     P0 = P(t=k)(P/F,i,k)     F = A_total (F/A,i,N)\n"
    "Pure textbook gradient (0, G, 2G...): set A' = 0, Increasing, k = 0.",
    "Slide checks: default = 2023 midterm -> A_total 6,562.9, F20 = 130,102.7 (slide rounds factors; exact 130,105). "
    "Truck: 12%, N=5, A'=1000, G=250, Incr., k=0, T=0, C0=0 -> PW 5,204.07. "
    "Declining: 10%, N=5, A'=1200, G=200 -> A_total 837.98.",
    kw="linear gradient ag")


def c_arith_solve(v):
    i, n, G, d, k, PW = v["i"], v["N"], v["G"], v["dir"], v["k"], v["PW"]
    sgn = 1 if d == "Increasing" else -1
    ag = AG(i, n)
    At = PW / (PA(i, n) * (1 + i) ** (-k))
    return [O("(A/G, i, N)", fac(ag)), O("A_total needed", money(At)),
            K("First flow  A' needed", money(At - sgn * G * ag))], None


reg("Gradients", "Arithmetic: Solve for A'", "Given the present worth, find the first cash flow (Q9 2024)",
    [Field("i", "Interest rate per period, i (%)", "6", "pct"), Field("N", "Number of flows, N", "12"),
     Field("G", "Gradient, G ($) (positive)", "5000"),
     Field("dir", "Direction", opts=["Decreasing", "Increasing"], kind="choice"),
     Field("k", "Delay k (first flow at t = k+1)", "2"),
     Field("PW", "Target present worth at t=0 ($)", "715890.3")],
    c_arith_solve, "A_total = PW / [(P/A,i,N)(P/F,i,k)]      A' = A_total -/+ G(A/G,i,N)",
    "Slide check (Q9 2024): defaults -> A' = 120,000.")


def c_geo(v):
    i, g, n, A, k, T = v["i"], v["g"], v["N"], v["A"], v["k"], v["T"]
    f = PAg(i, g, n)
    at_k = A * f
    pw = at_k * (1 + i) ** (-k)
    return [O("Growth-adjusted rate  i° = (1+i)/(1+g) - 1", pc(i0 := I0(i, g), 5)),
            O("(P/A, g, i, N)", "%.5f" % f),
            O("Value at t = k  (one period before 1st flow)", money(at_k)),
            K("Present worth at t = 0", money(pw)),
            K("Future worth at t = k+N (last flow)", money(at_k * (1 + i) ** n)),
            O("Equivalent value at time T", money(pw * (1 + i) ** T)),
            O("Last cash flow  A(1+g)^(N-1)", money(A * (1 + g) ** (n - 1)))], None


reg("Gradients", "Geometric Gradient  A, A(1+g)...", "Growing/shrinking series: PW, FW, value at T",
    [Field("i", "Interest rate per period, i (%)", "1.5", "pct"), Field("g", "Growth rate per period, g (%)", "0.25", "pct"),
     Field("N", "Number of flows, N", "24"), Field("A", "First cash flow, A ($)", "8000"),
     Field("k", "Delay k (first flow at t = k+1)", "0"), Field("T", "Time T for equivalent value", "24")],
    c_geo,
    "i° = (1+i)/(1+g) - 1      (P/A,g,i,N) = (P/A,i°,N)/(1+g)      P = A (P/A,g,i,N)\n"
    "If g = i then i° = 0 and P = N A/(1+g).   g > i gives a NEGATIVE i° - use the formula, not a table.",
    "Slide checks: Tru-Test (defaults) -> PW 164,580 (slide rounds i° to 1.25%; exact 164,643). "
    "A=54,600, g=7%, i=12%, N=5 -> 222,937. A=380, g=8%, i=5%, N=4 -> 1,511. "
    "A=5500, g=3%, i=12%, N=30, k=0, T=30 -> FW 1,682,235. "
    "Reginald: A=10,000, g=10%, i=20%, N=10, k=0, T=10 -> 359,801 (g=20%, i=10% -> 359,790).",
    kw="growth inflation reginald")


def a_geosolve(v):
    return {"F": {"F"}, "P": {"P"}}[v["mode"][0]] | {"i", "g", "N", "k"}


def c_geosolve(v):
    i, g, n, k = v["i"], v["g"], v["N"], v["k"]
    f = PAg(i, g, n)
    if v["mode"][0] == "F":
        A = v["F"] / (f * (1 + i) ** n)
    else:
        A = v["P"] * (1 + i) ** k / f
    return [O("(P/A, g, i, N)", "%.5f" % f), K("First cash flow  A needed", money(A))], None


reg("Gradients", "Geometric: Solve for First Deposit", "Given a future (or present) target, find A",
    [Field("mode", "Target is", opts=["F (future worth at end)", "P (present worth at t=0)"], kind="choice"),
     Field("F", "Target future worth, F ($)", "1000000"), Field("P", "Target present worth, P ($)", "164580"),
     Field("i", "Interest rate per period, i (%)", "8", "pct"), Field("g", "Growth rate per period, g (%)", "6", "pct"),
     Field("N", "Number of deposits, N", "20"), Field("k", "Delay k (first flow at t = k+1)", "0")],
    c_geosolve, "F = A (P/A,g,i,N)(F/P,i,N)  ->  A = F / [(P/A,g,i,N)(F/P,i,N)]        P0 = A (P/A,g,i,N)(P/F,i,k)",
    "Slide check (retirement): F=1,000,000, i=8%, g=6%, N=20 -> A = 13,757.", active=a_geosolve, kw="retirement")


# ---------- Capital recovery etc ----------
def c_caprec(v):
    P, S, n, i, B = v["P"], v["S"], v["N"], v["i"], v["B"]
    A = (P - S) * AP(i, n) + S * i
    outs = [K("Capital recovery cost = required net annual savings", money(A)),
            O("Check  P(A/P) - S(A/F)", money(P * AP(i, n) - S * AF(i, n))),
            O("(A/P, i, N)", fac(AP(i, n)))]
    if B:
        outs += [O("Actual net annual benefit", money(B)), O("Benefit - capital recovery cost", money(B - A)),
                 K("Justified?", "YES" if B >= A else "NO")]
    return outs, None


reg("Capital & Rates", "Capital Recovery Cost", "Required annual savings to justify a purchase (ABC-Plastic)",
    [Field("P", "Purchase price, P ($)", "800000"), Field("S", "Salvage value, S ($)", "150000"),
     Field("N", "Useful life, N", "8"), Field("i", "Interest rate per period, i (%)", "9", "pct"),
     Field("B", "Actual net annual benefit ($) (0 = skip)", "0")],
    c_caprec, "A = (P - S)(A/P,i,N) + S i        (same as P(A/P) - S(A/F))",
    "Slide checks: 71,000 / 8,000 / 5 yrs / 15% -> 19,994 (table) | 500,000 / 100,000 / 10 yrs / 6% -> 60,348.",
    kw="abc plastic injection molding savings equivalent annual cost")


def c_maxprice(v):
    A, S, n, i = v["A"], v["S"], v["N"], v["i"]
    return [O("PW of the savings   A(P/A,i,N)", money(A * PA(i, n))), O("PW of the salvage   S(P/F,i,N)", money(S * PF(i, n))),
            K("Maximum price you can afford", money(A * PA(i, n) + S * PF(i, n)))], None


reg("Capital & Rates", "Maximum Price to Pay", "Annual savings + salvage -> most you should pay now",
    [Field("A", "Annual savings, A ($)", "80000"), Field("S", "Salvage value, S ($)", "100000"),
     Field("N", "Life, N", "10"), Field("i", "Interest rate per period, i (%)", "8", "pct")],
    c_maxprice, "P = A(P/A,i,N) + S(P/F,i,N)",
    "Slide checks: 80,000/yr, 8%, 10 yrs -> 536,808 with no salvage; with 100,000 salvage -> 583,127 (slide uses rounded table factors; exact 583,126).", kw="wave soldering")


def c_capval(v):
    A, i, F0 = v["A"], v["i"], v["F0"]
    return [K("Capitalized value  A / i", money(A / i)), K("Total PW = first cost + A / i", money(F0 + A / i))], None


reg("Capital & Rates", "Capitalized Value (N -> infinity)", "Perpetuities: P = A / i",
    [Field("A", "Recurring amount per period, A ($)", "15000"), Field("i", "Interest rate per period, i (%)", "10", "pct"),
     Field("F0", "First cost at t = 0 ($) (0 if none)", "1500000")],
    c_capval, "P = A / i",
    "Slide checks: Tucson reservoir (1.5M + 15,000 at 10%) -> 1,650,000 | bypass (500,000 - 125,000 at 10%, no first cost) "
    "-> 3,750,000 | lottery: 1000/week at 0.14% -> 714,285.7.", kw="perpetuity infinite")


def a_eff(v):
    return {"r"} if v.get("_cont") else {"r", "m"}


def c_eff(v):
    r, m = v["r"], v["m"]
    cols = [0.06, 0.10, 0.12, 0.20, 0.24, 0.25]
    rows = []
    for mm in (1, 2, 4, 12, 52, 365):
        rows.append([str(mm)] + ["%.4f%%" % (((1 + c / mm) ** mm - 1) * 100) for c in cols])
    rows.append(["cont."] + ["%.4f%%" % ((math.exp(c) - 1) * 100) for c in cols])
    tab = (["m \\ r"] + ["%d%%" % round(c * 100) for c in cols], rows)
    if v.get("_cont"):
        return [N("Continuous compounding is ON  (m -> infinity, so m is not used)."),
                K("Effective annual rate  i_e = e^r - 1", pc(math.exp(r) - 1)),
                O("e^r", "%.6f" % math.exp(r)),
                O("For comparison: daily compounding (m = 365)", pc((1 + r / 365) ** 365 - 1)),
                N("Table: effective annual rate for nominal rate (columns) and m per year (rows).")], tab
    return [O("Rate per compounding period  i_s = r/m", pc(r / m, 6)),
            K("Effective annual rate  i_e = (1+r/m)^m - 1", pc((1 + r / m) ** m - 1)),
            O("For comparison: continuous compounding  i_e = e^r - 1", pc(math.exp(r) - 1)),
            N("Table: effective annual rate for nominal rate (columns) and m per year (rows).")], tab


reg("Capital & Rates", "Nominal -> Effective Rate", "i_e from r and m; has a continuous-compounding switch",
    [Field("r", "Nominal annual rate, r (%)", "24", "pct"), Field("m", "Compounding periods per year, m", "365")],
    c_eff, "i_e = (1 + r/m)^m - 1          continuous: i_e = e^r - 1",
    "Slide checks: 24% daily -> 27.11% | 12% continuous -> 12.75% | 25% semi-annual 26.56%, quarterly 27.44%, continuous 28.40%. "
    "Toggle continuous compounding with Ctrl+K.",
    active=a_eff, notable=True, contbtn=True, kw="ear effective apr continuous")


def c_eff2nom(v):
    ie, m = v["ie"], v["m"]
    s = (1 + ie) ** (1 / m) - 1
    return [O("Rate per compounding period", pc(s, 6)), K("Nominal annual rate  r = m[(1+i_e)^(1/m) - 1]", pc(m * s))], None


reg("Capital & Rates", "Effective -> Nominal Rate", "Find r when you know i_e and m",
    [Field("ie", "Effective annual rate, i_e (%)", "8.2432", "pct"), Field("m", "Compounding periods per year, m", "4")],
    c_eff2nom, "r = m[(1 + i_e)^(1/m) - 1]", "Check: 8% nominal compounded quarterly = 8.2432% effective (slide rounds to 8.24%), so 8.2432 -> 8.0000%.")


def c_payper(v):
    r, m, k = v["r"], v["m"], v["k"]
    return [K("Effective rate per payment period  (1+r/m)^(m/k) - 1", pc((1 + r / m) ** (m / k) - 1, 6)),
            N("Use this as 'i' in every factor when cash flows come once per payment period "
              "(e.g. quarterly deposits with annual withdrawals).")], None


reg("Capital & Rates", "Rate per Payment Period", "Compounding differs from payment frequency",
    [Field("r", "Nominal annual rate, r (%)", "6", "pct"), Field("m", "Compounding periods per year, m", "4"),
     Field("k", "Payments per year, k", "1")],
    c_payper, "i = (1 + r/m)^(m/k) - 1", "Example: 6% compounded quarterly with annual payments -> 6.1364%.")


def c_double(v):
    i = v["i"]
    return [O("Simple interest   N = 1/i", num(1 / i)), K("Compound annually   N = ln2/ln(1+i)", num(math.log(2) / math.log(1 + i))),
            O("Continuous (nominal r = i)   N = ln2/ln(e^r)", num(math.log(2) / i)),
            O("Rule of 72   N = 72/(i in %)", num(72 / (i * 100)))], None


reg("Capital & Rates", "Doubling Time", "How long to double an amount (simple / compound / continuous)",
    [Field("i", "Interest rate per year, i (%)", "11", "pct")],
    c_double, "Simple N=1/i    Compound N=ln2/ln(1+i)    Continuous N=ln2/r    Rule of 72: N=72/i%",
    "Slide check (11%): simple 9.09 yrs, compound 6.64 (doubles in year 7), continuous 6.30 yrs.")


# ---------- Bonds ----------
def bond_price(face, c, i, n, now):
    if now:
        return c + c * PA(i, n - 1) + face * PF(i, n - 1)
    return c * PA(i, n) + face * PF(i, n)


BOND_FIELDS = [Field("face", "Face (par) value ($)", "10000"), Field("cr", "Stated coupon rate, annual (%)", "4.8", "pct"),
               Field("m", "Coupon payments per year", "4"), Field("yrs", "Years to maturity", "30"),
               Field("mr", "Market rate, nominal annual (%)", "6", "pct", hint="Compounded at the coupon frequency"),
               Field("first", "First coupon paid", opts=["End of period 1", "Now (t=0)"], kind="choice")]


def c_bond(v):
    face, cr, m, yrs, mr = v["face"], v["cr"], v["m"], v["yrs"], v["mr"]
    c, i, n = face * cr / m, mr / m, round(yrs * m)
    require(n>=1 and int(m)==m and m>0 and math.isclose(yrs*m,n),"Check coupon count and term.")
    p = bond_price(face, c, i, n, v["first"].startswith("Now"))
    return [O("Coupon per period  C = Face x rate / m", money(c)), O("Market rate per period, i", pc(i, 4)),
            O("Number of coupon payments, n", "%d" % n), K("Bond present worth (price today)", money(p)),
            O("Premium or discount?", "Premium (above par)" if p > face + 1e-9 else ("Discount (below par)" if p < face - 1e-9 else "At par"))], None


reg("Loans & Bonds", "Bond Price", "PW of coupons + PW of face value",
    BOND_FIELDS, c_bond,
    "P = C(P/A,i,n) + Face(P/F,i,n)      C = Face x coupon rate / payments per year\n"
    "If the first coupon is paid NOW: P = C + C(P/A,i,n-1) + Face(P/F,i,n-1)",
    "Slide checks: T-bond (defaults) -> 8,335.04 | face 5000, coupon 6%/yr quarterly, 9 yrs, market 8%, first coupon NOW -> 4,450.08 "
    "(same bond, first coupon end of qtr 1 -> 4,362.76). The slides use rounded table factors; exact math gives 4,450.03 and 4,362.78.", kw="coupon face par premium discount")


def c_yield(v):
    face, cr, m, yrs, price = v["face"], v["cr"], v["m"], v["yrs"], v["price"]
    c, n, now = face * cr / m, round(yrs * m), v["first"].startswith("Now")
    require(math.isclose(m*yrs,n) and int(m)==m and n>=1 and m>0 and price>0 and face>0 and c>=0,"Check price, face, frequency and term.")
    require(n<=10000,"Limit the bond to 10,000 coupons.")
    cf = [-price]+[c]*n
    if now:
        cf.pop()
        cf[0]+=c
    cf[-1]+=face
    rs = all_rates(cf)
    require(len(rs)==1, "No unique periodic yield for these cash flows.")
    i=rs[0]
    return [O("Yield per period", pc(i, 5)), K("Nominal annual yield", pc(i * m, 4)),
            O("Effective annual yield", pc((1 + i) ** m - 1, 4))], None


reg("Loans & Bonds", "Bond Yield from Price", "Market rate implied by the price you pay",
    BOND_FIELDS[:4] + [Field("price", "Price you would pay ($)", "8000"), BOND_FIELDS[5]],
    c_yield, "Find i such that  price = C(P/A,i,n) + Face(P/F,i,n)   (solved numerically)",
    "Check: price from the Bond Price screen (8,335.04 for the defaults) returns 6.00% nominal.")


# ---------- Loans ----------
def c_loan(v):
    P, i, n = v["P"], v["i"], int(round(v["N"]))
    A = P * AP(i, n)
    bal, rows = P, []
    for k in range(1, n + 1):
        it = bal * i
        end = bal + it - A
        rows.append([str(k), "%.2f" % bal, "%.2f" % it, "%.2f" % A, "%.2f" % max(end, 0) if abs(end) > 1e-6 else "0.00"])
        bal = end
    return [K("Payment per period  A = P(A/P,i,N)", money(A)), O("(A/P, i, N)", fac(AP(i, n))),
            O("Total paid", money(A * n)), O("Total interest", money(A * n - P))], \
        (["#", "Begin balance", "Interest", "Payment", "End balance"], rows)


reg("Loans & Bonds", "Loan Payment + Schedule", "Payment per period and full amortization table",
    [Field("P", "Loan amount, P ($)", "50000"),
     Field("i", "Interest rate PER PAYMENT PERIOD (%)", "6/12", "pct", hint="6% nominal monthly -> type 6/12 (= 0.5% per month)"),
     Field("N", "Number of payments, N", "60")],
    c_loan, "A = P(A/P,i,N)      interest_k = balance_(k-1) x i",
    "Slide check: Mustang $50,000, 6%/12, 60 months -> 966.50 on the slide (table factor); exact 966.64. At 5.9%: i = 0.059/12 -> ~964.3.",
    kw="mortgage car amortization")


def c_payoff(v):
    P, r, m, Np, A = v["P"], v["r"], v["m"], int(round(v["Np"])), v["A"]
    if m <= 0:
        raise InputError("Payments per year must be above 0.")
    i = r / m
    outs = [O("Rate per payment period  i = r/m", pc(i, 5))]
    if Np > 0:
        outs += [O("(A/P, i, %d)" % Np, fac(AP(i, Np))),
                 K("Planned payment  A = P(A/P,i,N)", money(P * AP(i, Np)))]
    if A <= 0:
        raise InputError("Enter the payment you will actually make each period.")
    if A <= P * i + 1e-9:
        raise InputError("That payment (%s) does not even cover the interest (P x i = %s), so the debt is never paid off."
                         % (money(A), money(P * i)))
    target = P / A
    n_exact = P/A if i == 0 else -math.log1p(-P*i/A) / math.log1p(i)
    # linear interpolation between the two table rows (P/A,i,N) that bracket P/A
    n0 = int(math.floor(n_exact))
    f0, f1 = (PA(i, n0) if n0 >= 1 else 0.0), PA(i, n0 + 1)
    n_interp = n0 + (target - f0) / (f1 - f0) if f1 != f0 else n_exact
    n_use = n_interp if TBL[0] else n_exact
    full = int(math.floor(n_use + 1e-12))
    pay = full + (0 if abs(n_use - full) < 1e-9 else 1)
    last = (P - A * (PA(i, full) if full >= 1 else 0.0)) * FPz(i, full + 1) if pay > full else A
    outs += [O("Target factor  (P/A, i, N) = P / A", "%.5f" % target),
             O("N by the formula  -ln(1 - P i/A) / ln(1+i)", num(n_exact)),
             O("N by linear interpolation in the (P/A) table", num(n_interp)),
             K("Number of payments needed  (round up)", "%d" % pay),
             O("... in years", num(pay / m, 2)),
             O("Full-size payments", "%d" % full),
             K("Last payment (period %d)" % pay, money(last))]
    return outs, None


reg("Loans & Bonds", "Loan Payment & Payoff Time", "Planned payment, how many payments at a bigger payment, and the last one",
    [Field("P", "Loan / investment amount, P ($)", "800000"),
     Field("r", "Nominal annual interest rate, r (%)", "5", "pct"),
     Field("m", "Payments (and compounding) per year, m", "1", hint="Annual payments -> 1. Monthly savings, 6% compounded monthly -> r = 6, m = 12"),
     Field("Np", "Planned number of payments (0 = skip)", "15"),
     Field("A", "Payment you actually make each period, A ($)", "100000")],
    c_payoff,
    "A = P(A/P,i,N)      (P/A, i, N) = P / A  ->  N = -ln(1 - P i/A)/ln(1+i)\n"
    "Last = [P - A(P/A,i,N_full)](F/P,i,N_full+1)      i = r/m",
    "Slide check (2023 Q6): 300,000 at 5%, 50,000/yr (planned 0) -> 8 payments, last payment 15,779.21 on the slide (rounded table factors); "
    "exact math gives 15,781.19. In TABLE mode, N comes from linear interpolation between the two (P/A) table rows.",
    kw="payoff payback recoup last payment loan solar panels")


# ---------- Depreciation ----------
def a_dep(v):
    base = {"P", "S", "N", "n"}
    return base | ({"d"} if v["dsrc"] == "Given d" else set())


def c_dep(v):
    P, S, N, n = v["P"], v["S"], int(round(v["N"])), v["n"]
    d = v["d"] if v["dsrc"] == "Given d" else 1 - (S / P) ** (1.0 / N)
    require(0 <= n <= N and 0 <= d <= 1,"Check the year, life, and depreciation rate.")
    sl = (P - S) / N
    bvs = P - n * sl
    bvd = P * (1 - d) ** n
    rows = []
    for t in range(0, N + 1):
        if t == 0:
            rows.append(["0", "", "", "%.2f" % P, "", "", "%.2f" % P])
        else:
            bd = P * (1 - d) ** t
            rows.append([str(t), "%.2f" % sl, "%.2f" % (t * sl), "%.2f" % (P - t * sl),
                         "%.2f" % (P * (1 - d) ** (t - 1) * d), "%.2f" % (P - bd), "%.2f" % bd])
    return [O("Declining-balance rate used, d", "%.6f" % d), H("Straight-line (SLD)"),
            O("Charge per year  (P-S)/N", money(sl)), K("SLD book value at end of year n", money(bvs)),
            O("Accumulated depreciation, year n", money(n * sl)), H("Declining-balance (DBD)"),
            O("Charge in year n  BV(n-1) x d", money(P * (1 - d) ** (n - 1) * d if n else 0)),
            K("DBD book value at end of year n  P(1-d)^n", money(bvd)),
            K("Charge in the NEXT year (n+1)  BV(n) x d", money(bvd * d)),
            O("Accumulated depreciation, year n", money(P - bvd))], \
        (["Year", "SLD charge", "SLD accum", "SLD BV", "DBD charge", "DBD accum", "DBD BV"], rows)


reg("Other", "Depreciation (SLD and DBD)", "Book value, charge, accumulated, full schedule",
    [Field("P", "Purchase price, P ($)", "250000"), Field("S", "Salvage value, S ($)", "10000"),
     Field("N", "Useful life, N (years)", "6"),
     Field("dsrc", "Declining-balance rate d", opts=["From salvage value", "Given d"], kind="choice"),
     Field("d", "Given d (%) (if 'Given d')", "20", "pct"), Field("n", "Year n of interest", "4")],
    c_dep,
    "SLD: D = (P-S)/N     BV(n) = P - n(P-S)/N          DBD: BV(n) = P(1-d)^n     D(n) = BV(n-1) d\n"
    "d from salvage:  d = 1 - (S/P)^(1/N)",
    "Slide checks: P=14,000, S=3,000, N=7 -> SLD BV(1)=12,429, BV(4)=7,714 | d=20% (given): BV(1)=11,200, BV(4)=5,734, BV(7)=2,936.",
    active=a_dep, kw="book value sherbrooke")


def c_dep2(v):
    p, y, cv, h = v["p"], v["y"], v["cv"], v["h"]
    d = 1 - (cv / p) ** (1 / y)
    return [O("Estimated rate  d = 1 - (current/price)^(1/years)", "%.6f" % d), K("Projected book value at the horizon", money(p * (1 - d) ** h))], None


reg("Other", "Depreciation: Estimate d", "Find d from an observed value, then project (smokehouse)",
    [Field("p", "Original purchase price ($)", "245000"), Field("y", "Years since purchase", "3"),
     Field("cv", "Current value ($)", "180000"), Field("h", "Project value this many years after purchase", "20")],
    c_dep2, "d = 1 - (BV/P)^(1/n)        BV(h) = P(1-d)^h", "Slide check: d = 0.097663, value after 20 years = $31,372.")


# ---------- Varying rates ----------
def c_vary(v):
    rates, dep = v["rates"], v["dep"]
    n = len(rates)
    dep = dep + [0.0] * (n + 1 - len(dep))
    bal = dep[0]
    rows = [["0", "", "%.2f" % dep[0], "%.2f" % bal]]
    for t in range(1, n + 1):
        bal = bal * (1 + rates[t - 1]) + dep[t]
        rows.append([str(t), "%.4f%%" % (rates[t - 1] * 100), "%.2f" % dep[t], "%.2f" % bal])
    return [K("Balance at end of period %d" % n, money(bal)),
            N("Balance(t) = Balance(t-1) x (1 + rate of period t) + deposit(t).  Use negative numbers for withdrawals.")], \
        (["t", "Rate", "Deposit", "Balance"], rows)


reg("Other", "Varying Interest Rates", "Future value when the rate changes from period to period",
    [Field("rates", "Rate for periods 1,2,3... (% list)", "5, 6, 6, 4, 4", "plist", hint="One rate per period"),
     Field("dep", "Deposits at t=0,1,2,... (list)", "300, 0, 500, 0, 400", "list", hint="Missing entries count as 0")],
    c_vary, "Balance(t) = Balance(t-1)(1 + i_t) + deposit(t)",
    "The default numbers are PLACEHOLDERS (the slide example is an image) - type your own.", kw="different rates")


# ---------- Amanda Q2 ----------
def c_amanda(v):
    r, m, A1, G, Nq, g, Nw = v["r"], v["m"], v["A1"], v["G"], v["Nq"], v["g"], int(round(v["Nw"]))
    iq = r / m
    ie = (1 + iq) ** m - 1
    At = A1 + G * AG(iq, Nq)
    F = At * FA(iq, Nq)
    X = F / PAg(ie, g, Nw)
    rows = []
    for k in range(1, Nw + 1):
        w = X * (1 + g) ** (k - 1)
        rows.append(["Year %g" % (Nq / m + k), "%.2f" % w, "%.2f" % (w / (1 + ie) ** k)])
    return [H("Part 1: amount accumulated right after the last deposit"),
            O("Rate per deposit period  i_q = r/m", pc(iq, 4)), O("A_total = A' + G(A/G,i_q,N)", money(At)),
            K("Accumulated amount  F = A_total (F/A,i_q,N)", money(F)),
            O("Last deposit  A' + (N-1)G", money(A1 + (Nq - 1) * G)),
            H("Part 2: first annual withdrawal X"),
            O("Effective annual rate  i_e = (1+i_q)^m - 1", pc(ie, 4)),
            O("(P/A, g, i_e, N)", "%.5f" % PAg(ie, g, Nw)),
            K("First withdrawal  X = F / (P/A,g,i_e,N)", money(X)),
            O("Last withdrawal  X(1+g)^(N-1)", money(X * (1 + g) ** (Nw - 1)))], \
        (["Withdrawal", "Amount", "PW at end of deposits"], rows)


reg("Other", "Quarterly Gradient -> Annual Withdrawals", "Quiz 5 Q2 (Amanda): deposits with G, then growing withdrawals",
    [Field("r", "Nominal annual rate, r (%)", "6", "pct"), Field("m", "Compounding / deposit periods per year", "4"),
     Field("A1", "First deposit, A' ($)", "12000"), Field("G", "Gradient per deposit, G ($)", "600"),
     Field("Nq", "Number of deposits", "60"), Field("g", "Annual growth of withdrawals, g (%)", "2", "pct"),
     Field("Nw", "Number of annual withdrawals", "15")],
    c_amanda,
    "i_q = r/m   A_total = A' + G(A/G,i_q,N)   F = A_total(F/A,i_q,N)\n"
    "i_e = (1+i_q)^m - 1   F = X (P/A,g,i_e,Nw)  ->  X = F / (P/A,g,i_e,Nw)",
    "Defaults = Amanda: F = 2,603,162 and X = 239,737.", kw="amanda quiz 5 q2")


# ---------- Interest table ----------
def c_table(v):
    i, nmax = v["i"], min(int(v["Nmax"]), 600)
    rows = [[str(n), "%.5f" % FP(i, n), "%.5f" % PF(i, n), "%.5f" % AF(i, n), "%.5f" % FA(i, n),
             "%.5f" % AP(i, n), "%.5f" % PA(i, n), "%.5f" % AG(i, n)] for n in range(1, nmax + 1)]
    return [N("Appendix A style table for i = %s. Scroll with the mouse wheel." % pc(i, 4))], \
        (["N", "(F/P)", "(P/F)", "(A/F)", "(F/A)", "(A/P)", "(P/A)", "(A/G)"], rows)


reg("Other", "Interest Table (any rate)", "Appendix A table for any rate you type, N = 1..max",
    [Field("i", "Interest rate per period, i (%)", "5", "pct", hint="Any rate works, e.g. 0.492 or 4.67"),
     Field("Nmax", "Largest N to show", "40")],
    c_table, "Columns: (F/P) (P/F) (A/F) (F/A) (A/P) (P/A) (A/G)", kw="appendix lookup")


# ---------- Cheat sheet ----------
def c_cheat(v):
    L = [
        H("Factor formulas"),
        O("(F/P,i,N)", "(1+i)^N"), O("(P/F,i,N)", "1/(1+i)^N"), O("(A/F,i,N)", "i/((1+i)^N - 1)"),
        O("(F/A,i,N)", "((1+i)^N - 1)/i"), O("(A/P,i,N)", "i(1+i)^N/((1+i)^N - 1)"),
        O("(P/A,i,N)", "((1+i)^N - 1)/(i(1+i)^N)"), O("(A/G,i,N)", "1/i - N/((1+i)^N - 1)"),
        O("i° and (P/A,g,i,N)", "(1+i)/(1+g)-1 ;  (P/A,i°,N)/(1+g)"),
        O("Capitalized value", "P = A/i"), O("Capital recovery", "A = (P-S)(A/P,i,N) + S i"),
        O("Effective rate", "(1+r/m)^m - 1   |   e^r - 1"),
        H("Timing rules that cost marks"),
        N("1. Annuity: first payment at the END of period 1. A payment at t=0 is not part of the series. For a series that "
          "starts later, use (P/A,i,n) then discount (s-1) periods."),
        N("2. Arithmetic gradient: the textbook gradient is 0 at t=1 and G at t=2. For A' +/- G convert first: "
          "A_total = A' +/- G(A/G,i,N), then use A_total as an ordinary annuity."),
        N("3. Convert at the START of the series (one period before the first flow), then move to the time you need."),
        N("4. Geometric gradient: if g = i use P = N A/(1+g). If g > i, i° is negative - formula only, not in the tables."),
        N("5. Quarterly deposits with annual withdrawals: i_q = r/4 for deposits, but the EFFECTIVE annual rate "
          "(1+i_q)^4 - 1 for annual flows."),
        N("6. Bonds: coupon uses the stated coupon rate; discounting uses the market rate. Check whether the first coupon "
          "is NOW (t=0) or at the end of period 1."),
        N("7. 'How many years' answers: round UP to whole periods, but remember the last payment is smaller."),
        N("8. Table factors are rounded to 4-5 digits, so answers can differ from this program by a few cents/dollars. "
          "Report to the precision your prof asks for."),
    ]
    return L, None


reg("Other", "Formula Cheat Sheet", "All formulas and the timing rules that cost marks", [], c_cheat, "", kw="help formulas rules")

# =====================================================================
#  MODULE 4: COMPARISON METHODS (PW / AW / MARR)
# =====================================================================
def c_pwproj(v):
    P, A, S, n, i = v["P"], v["A"], v["S"], v["N"], v["i"]
    pa, pf = PA(i, n), PF(i, n)
    ben = A * pa + S * pf
    pw = -P + ben
    yrs = whole(n,10000)
    flows = [-P] + [A] * yrs
    if yrs >= 1:
        flows[-1] += S
    r = all_rates(flows) if yrs >= 1 else []
    dec = "ACCEPT  (PW > 0)" if pw > 1e-9 else ("REJECT  (PW < 0)" if pw < -1e-9 else "Marginally acceptable  (PW = 0)")
    return [K("Present worth  PW = -P + A(P/A,i,N) + S(P/F,i,N)", money(pw)),
            K("Decision at this MARR", dec),
            O("PW of the benefits (what investors would pay)", money(ben)),
            O("Annual worth  AW = PW (A/P,i,N)", money(pw * AP(i, n))),
            O("(P/A, i, N)", fac(pa)), O("(P/F, i, N)", fac(pf)),
            O("Break-even rate (IRR: the MARR where PW = 0)", rates_text(r))], None


reg("Comparison", "PW of a Project (accept / reject)", "Module 4: PW at the MARR from first cost, net annual benefit, salvage",
    [Field("P", "First cost, P ($)", "650000"),
     Field("A", "Net annual benefit, A ($)  (benefits - costs)", "162500"),
     Field("S", "Salvage value, S ($)", "0"), Field("N", "Life, N (years)", "8"),
     Field("i", "MARR, i (%)", "15", "pct")],
    c_pwproj,
    "PW = -P + A(P/A,i,N) + S(P/F,i,N)      PW > 0 accept  |  PW < 0 reject  |  PW = 0 marginal\n"
    "If the benefit is a cost reduction:  A = old annual cost - new annual cost.",
    "Slide checks: XL Chemicals (defaults; 215,500 - 53,000 = 162,500) -> 79,187 (table) | Steve's network: 70,000 / 30,000 / 0 / 5 / 20% "
    "-> 19,718, investors would pay 89,718 | Margaret: 28,000 / 5,000 / 3,000 / 10 / 15% -> -2,164 | "
    "Automation: 15,000 / 2,800 (= 9,200 - 6,400) / 0 / 10 / 9% -> 2,970.",
    kw="marr accept reject independent module 4 present worth project xl chemicals steve margaret")


def _alt(P, A, S, n, i, L):
    cyc = -P + A * PA(i, n) + S * PF(i, n)
    reps = L // n
    pw = cyc * (1 + sum(PF(i, r * n) for r in range(1, reps)))
    aw = -P * AP(i, n) + A + S * AF(i, n)
    return pw, aw, reps


def c_compare(v):
    i = v["i"]
    n1, n2 = int(round(v["N1"])), int(round(v["N2"]))
    if n1 < 1 or n2 < 1:
        raise InputError("Both lives must be at least 1 year.")
    L = n1 * n2 // math.gcd(n1, n2)
    if L > 600:
        raise InputError("The lives need a common study period over 600 years - compare by annual worth by hand.")
    pw1, aw1, r1 = _alt(v["P1"], v["A1"], v["S1"], n1, i, L)
    pw2, aw2, r2 = _alt(v["P2"], v["A2"], v["S2"], n2, i, L)
    best = "Alternative 1" if pw1 > pw2 else ("Alternative 2" if pw2 > pw1 else "Tie")
    return [H("Study period"),
            O("Common study period (LCM of the two lives)", "%d years" % L),
            O("Repeats of Alt 1 / Alt 2 in that period", "%d / %d" % (r1, r2)),
            H("Present worth (largest wins)"),
            K("PW of Alternative 1", money(pw1)), K("PW of Alternative 2", money(pw2)),
            H("Annual worth (largest wins)"),
            O("AW of Alternative 1 (own life)", money(aw1)), O("AW of Alternative 2 (own life)", money(aw2)),
            K("Better alternative", best), O("Difference in PW", money(abs(pw1 - pw2))),
            N("Costs are negative numbers, so for a cost-only comparison the winner is the LEAST negative PW "
              "(= smallest present cost). Replacements repeat the first cost and salvage every N years.")], None


reg("Comparison", "Compare Two Alternatives (PW / AW)", "Mutually exclusive projects, equal or unequal lives (repeated to the LCM)",
    [Field("P1", "Alt 1: first cost, P1 ($)", "0"), Field("A1", "Alt 1: net annual benefit ($) (a cost = negative)", "-9200"),
     Field("S1", "Alt 1: salvage, S1 ($)", "0"), Field("N1", "Alt 1: life, N1 (years)", "10"),
     Field("P2", "Alt 2: first cost, P2 ($)", "15000"), Field("A2", "Alt 2: net annual benefit ($) (a cost = negative)", "-6400"),
     Field("S2", "Alt 2: salvage, S2 ($)", "0"), Field("N2", "Alt 2: life, N2 (years)", "10"),
     Field("i", "MARR, i (%)", "9", "pct")],
    c_compare,
    "PW = -P + A(P/A,i,N) + S(P/F,i,N)     AW = -P(A/P,i,N) + A + S(A/F,i,N)\n"
    "Unequal lives: repeat each alternative until the lives match (LCM), then compare PW.",
    "Slide check (materials handling): Alt 1 PW = -59,042.84, Alt 2 PW = -56,073.28 at 9%, 10 years -> Alt 2 is cheaper (table factors).",
    kw="mutually exclusive alternatives lcm unequal lives cost compare")


def c_profile(v):
    cf, i, top, step = v["cf"], v["i"], v["top"], v["step"]
    if len(cf) < 2:
        raise InputError("Enter at least two cash flows (t = 0, 1, ...).")
    if step <= 0 or top < 0:
        raise InputError("The step must be above 0 and the top rate must not be negative.")

    def pw(r):
        return cf[0] + sum(c * PF(r, t) for t, c in enumerate(cf) if t > 0)
    r0 = all_rates(cf)
    rows = []
    for k in range(min(int(top / step + 1e-9), 400) + 1):
        r = k * step
        x = pw(r)
        rows.append(["%g%%" % round(r * 100, 4), "%.2f" % x, "Accept" if x > 0 else ("Reject" if x < 0 else "Marginal")])
    x = pw(i)
    return [K("PW at the MARR", money(x)),
            K("Decision", "ACCEPT" if x > 1e-9 else ("REJECT" if x < -1e-9 else "Marginal")),
            O("Break-even interest rate (IRR)", rates_text(r0)),
            O("PW at 0%  (just the sum of the flows)", money(sum(cf))),
            N("For non-simple flows, use PW at the stated MARR. A single IRR may mislead.")], \
        (["i (%)", "PW(i)", "At this MARR"], rows)


reg("Comparison", "PW Profile and Break-even Rate", "PW at the MARR plus a table of PW at many rates (Tiger Machine Tool)",
    [Field("cf", "Cash flows at t=0,1,2,... (list)", "-75000, 24400, 27340, 55760", "list", wide=True,
           hint="Negative = cost, positive = receipt. Put 0 for years with no flow."),
     Field("i", "MARR, i (%)", "15", "pct"),
     Field("top", "Table runs up to (%)", "40", "pct"), Field("step", "Table step (%)", "2", "pct")],
    c_profile, "PW(i) = sum of CF(t)(P/F,i,t)       Break-even rate: the i where PW(i) = 0",
    "Slide checks: Tiger (defaults) -> PW(15%) = 3,553 | PW(0%) = 32,500 | PW(20%) = -3,412 | break-even 17.45%. "
    "'Extreme MARR': -100000, 50000, 50000 at 5% -> -7,029.",
    kw="profile irr break-even tiger machine extreme marr")


def c_marr(v):
    costs, rates, B = v["costs"], v["rates"], v["B"]
    n = len(costs)
    if n == 0 or len(rates) != n:
        raise InputError("Need the same number of costs and rates (you have %d costs and %d rates)." % (n, len(rates)))
    order = sorted(range(n), key=lambda k: -rates[k])
    cum, spent, ok, first_rej, last_ok, rows = 0.0, 0.0, True, None, None, []
    for rank, k in enumerate(order, 1):
        cum += costs[k]
        if ok and cum <= B + 1e-9:
            status, spent, last_ok = "Fund", cum, k
        else:
            if ok:
                ok, first_rej = False, k
            status = "Reject"
        rows.append([str(rank), str(k + 1), num(costs[k], 2), pc(rates[k], 2), num(cum, 2), status])
    funded = sum(1 for r in rows if r[5] == "Fund")
    outs = [K("Projects funded", "%d of %d" % (funded, n)), O("Total spent of the budget", "%s of %s" % (num(spent, 2), num(B, 2)))]
    if last_ok is not None:
        outs.append(O("Lowest rate still funded", pc(rates[last_ok], 2)))
    if first_rej is not None:
        outs.append(K("MARR = rate of the best project NOT funded", pc(rates[first_rej], 2)))
    outs.append(N("Projects are ranked by rate of return and funded until the budget runs out. The slides draw the MARR at the "
                  "first project the budget cannot pay for."))
    return outs, (["Rank", "Project #", "Cost", "Rate", "Cumulative", "Decision"], rows)


reg("Comparison", "MARR from a Budget (Independent Projects)", "Rank projects by rate of return, accumulate cost, find the cut-off",
    [Field("costs", "Project costs, in input order (list)", "150, 50, 50, 100, 200, 100, 200, 250, 300, 300, 400", "list", wide=True),
     Field("rates", "Rates of return (% list, same order)", "30, 45, 38, 40, 35, 28, 18, 25, 20, 10, 15", "plist", wide=True),
     Field("B", "Total budget available", "1200")],
    c_marr, "Sort by rate of return (highest first) -> cumulative cost -> fund until the budget is used -> MARR = next rate down",
    "Slide check (budget 1,200 in $1000): fund the 8 best projects (45% down to 20%) -> MARR 18%.",
    kw="marr budget hurdle rate independent ranking cumulative")


# =====================================================================
#  MODULE 3 (VII): NON-STANDARD ANNUITIES AND GRADIENTS
# =====================================================================
def c_nsann(v):
    A, i, k, N_ = v["A"], v["i"], int(round(v["k"])), int(round(v["N"]))
    if k < 1 or N_ < k or N_ % k:
        raise InputError("N must be a whole multiple of k (a payment every k periods).")
    cnt = N_ // k
    rows, tot = [], 0.0
    for j in range(1, cnt + 1):
        t = j * k
        f = FP(i, N_ - t)
        tot += A * f
        rows.append([str(t), "%.2f" % A, fac(f), "%.2f" % (A * f)])
    ie = (1 + i) ** k - 1
    m2 = A * FA(ie, cnt)
    a3 = A * AF(i, k)
    m3 = a3 * FA(i, N_)
    pw = a3 * PA(i, N_)
    return [H("Future value at the end of period %d" % N_),
            K("Method 2: change the rate  F = A(F/A, i_e, N/k)", money(m2)),
            O("Method 1: add up each payment separately", money(tot)),
            K("Method 3: equivalent regular annuity", money(m3)),
            O("Effective rate per k periods  i_e = (1+i)^k - 1", pc(ie, 4)),
            O("Equivalent payment every period  A(A/F,i,k)", money(a3)),
            H("Present worth"),
            K("PW at t = 0  =  A(A/F,i,k)(P/A,i,N)", money(pw))], \
        (["t", "Payment", "(F/P,i,N-t)", "Value at N"], rows)


reg("Basics", "Non-Standard Annuity (every k periods)", "Payment every k periods but compounding every period: all 3 methods",
    [Field("A", "Payment, A ($)", "1000"), Field("i", "Interest rate per compounding period, i (%)", "4", "pct"),
     Field("k", "A payment every k periods, k", "4"), Field("N", "Total periods, N (multiple of k)", "20")],
    c_nsann,
    "M1: F = sum of A(F/P,i,N-t)      M2: i_e = (1+i)^k - 1,  F = A(F/A,i_e,N/k)\n"
    "M3: A_eq = A(A/F,i,k),  F = A_eq(F/A,i,N),  PW = A_eq(P/A,i,N)",
    "Slide checks: $1000 every 4 years for 20 years at 4% -> 7,013 (methods 1 and 2), 7,012 with table factors (method 3). "
    "Airport runway: 5,000,000 every 3 years, 60 years, 5% -> PW about 30,022,340.",
    kw="non standard nonstandard maintenance runway every fourth year periodic")


def c_daily(v):
    C, ppl, r, d, W = v["C"], v["ppl"], v["r"], int(round(v["d"])), int(round(v["W"]))
    if not 1 <= d <= 7 or W < 1:
        raise InputError("Deposit days per week must be 1 to 7, and weeks must be at least 1.")
    amt = C * ppl
    idv = r / 365.0
    iw = (1 + idv) ** 7 - 1
    wk = amt * (1 + idv) ** (8 - d) * FA(idv, d)
    F = wk * FA(iw, W)
    return [O("Contribution per day (all people)", money(amt)),
            O("Interest rate per day  r/365", pc(idv, 6)),
            O("Effective rate per week  (1 + r/365)^7 - 1", pc(iw, 5)),
            O("One week's deposits, valued at the end of that week", money(wk)),
            O("(F/A, i_week, W)", fac(FA(iw, W))),
            K("Total saved when withdrawn (start of week W+1)", money(F)),
            O("Total contributed (no interest)", money(amt * d * W))], None


reg("Basics", "Weekday Deposits, Daily Interest", "Deposit d days a week, interest every day (class-party savings)",
    [Field("C", "Deposit per person per day ($)", "0.25"), Field("ppl", "Number of people", "90"),
     Field("r", "Nominal annual rate, compounded daily (365), r (%)", "8", "pct"),
     Field("d", "Deposit days per week (Mon first, start of day)", "5"), Field("W", "Number of full weeks of deposits", "14")],
    c_daily,
    "Week value (Sunday evening) = C(1+r/365)^(8-d)(F/A,r/365,d)       i_week = (1+r/365)^7 - 1       F = week value (F/A,i_week,W)",
    "Slide check (EE class party): defaults -> about $1,592.56.", kw="class party weekly daily weekday")


def c_salgrow(v):
    sal, sp, g, r, m, N_ = v["sal"], v["sp"], v["g"], v["r"], int(round(v["m"])), int(round(v["N"]))
    X, xs, xm = v["X"], v["xs"], v["xm"]
    if m < 1 or N_ < 1:
        raise InputError("Deposits per year and years must be at least 1.")
    iq = r / m
    ie = (1 + iq) ** m - 1
    dep = sal / m * sp
    y1 = dep * FA(iq, m)
    f = PAg(ie, g, N_)
    P0 = y1 * f
    Fs = P0 * FP(ie, N_)
    xd = X * xs
    Fx = xd * FA(ie, N_) * (1 + iq) ** (m - xm)
    return [H("Salary savings (geometric gradient from year to year)"),
            O("Deposit each period in year 1", money(dep)),
            O("Rate per deposit period  r/m", pc(iq, 4)),
            O("Year 1 deposits accumulated at end of year 1  A(F/A,i,m)", money(y1)),
            O("Effective annual rate  i_e = (1+r/m)^m - 1", pc(ie, 4)),
            O("(P/A, g, i_e, N)", "%.5f" % f),
            O("Present worth of the yearly totals", money(P0)),
            K("Salary savings at end of year N", money(Fs)),
            H("Yearly gift (annuity every year)"),
            O("Amount saved from each gift", money(xd)),
            K("Gift savings at end of year N", money(Fx)),
            H("Total"), K("Total saved at the end of year N", money(Fs + Fx))], None


reg("Gradients", "Monthly Savings + Yearly Raise + Yearly Gift", "Example A: monthly deposits, salary rises g% a year, plus a yearly gift",
    [Field("sal", "Take-home pay in year 1 ($ per year)", "66000"), Field("sp", "Portion of salary saved (%)", "10", "pct"),
     Field("g", "Yearly raise, g (%)", "3", "pct"), Field("r", "Nominal annual rate, r (%)", "12", "pct"),
     Field("m", "Deposits and compounding per year, m", "12"), Field("N", "Number of years, N", "5"),
     Field("X", "Yearly gift ($)", "2000"), Field("xs", "Portion of the gift saved (%)", "50", "pct"),
     Field("xm", "Gift arrives at the end of month", "6", hint="June = 6")],
    c_salgrow,
    "A1 = deposit(F/A,i,m)    i_e = (1+i)^m - 1    P0 = A1(P/A,g,i_e,N)    F = P0(F/P,i_e,N)\n"
    "Gift: F = X(F/A,i_e,N)(1+i)^(m - month)",
    "Slide check (Example A): defaults -> salary 47,361 + gifts 6,836 = 54,197.", kw="example a salary raise birthday gift retirement")


# =====================================================================
#  Main Calculator: type every number you were given + the answer choices
# =====================================================================
FUNS = {"FP": FP, "PF": PF, "AF": AF, "FA": FA, "AP": AP, "PA": PA, "AG": AG}
FLBL = {"FP": "F/P", "PF": "P/F", "AF": "A/F", "FA": "F/A", "AP": "A/P", "PA": "P/A", "AG": "A/G"}
MSET = (2, 4, 12, 52, 365)


def _ps(i):
    s = ("%.4f" % (i * 100)).rstrip("0").rstrip(".")
    return (s or "0") + "%"


def _fn(x):
    if x == 0:
        return "0"
    d = max(0, 4 - int(math.floor(math.log10(abs(x)))))
    return "%.*f" % (min(d, 8), x)


def _astr(a):
    return ("{:,.4f}".format(a)).rstrip("0").rstrip(".")


def _valstr(kind, x):
    return {"$": money, "%": lambda z: pc(z, 4), "n": num, "f": _fn}[kind](x)


def _cv(kind, x):
    return x * 100.0 if kind == "%" else x


def mk(parts):
    """Recipe from parts [(sign, amount, [(factor, i, n), ...]), ...]; fn(txt) -> (value, text or None)."""
    def fn(txt):
        tot, s1, s2 = 0.0, [], []
        for k, (sg, amt, fl) in enumerate(parts):
            prod = amt
            fsym = fnu = ""
            for nm, i, n in fl:
                f = FUNS[nm](i, n)
                prod *= f
                if txt:
                    fsym += "(%s,%s,%g)" % (FLBL[nm], _ps(i), n)
                    fnu += "(%s)" % _fn(f)
            tot += sg * prod
            if txt:
                eff = sg if amt >= 0 else -sg
                sgn = ("-" if eff < 0 else "") if k == 0 else (" - " if eff < 0 else " + ")
                s1.append(sgn + money(abs(amt)) + fsym)
                s2.append(sgn + money(abs(amt)) + fnu)
        return tot, (("%s = %s = %s" % ("".join(s1), "".join(s2), money(tot))) if txt else None)
    return fn


def _cu(val, text):
    """Formula-only recipe (no table factors): val() -> number, text(x) -> string."""
    def fn(txt):
        x = val()
        return x, (text(x) if txt else None)
    return fn


def _facfn(nm, i, n):
    def fn(txt):
        x = FUNS[nm](i, n)
        return x, ("(%s,%s,%g) = %s" % (FLBL[nm], _ps(i), n, _fn(x)) if txt else None)
    return fn


def _geo(X, i, g, n, fut):
    def fn(txt):
        z = I0(i, g)
        f = PAg(i, g, n)
        x = X * f * (FP(i, n) if fut else 1.0)
        if not txt:
            return x, None
        return x, "i° = (1+i)/(1+g) - 1 = %s ;  (P/A,g,i,N) = (P/A,i°,N)/(1+g) = %s ;  %s = %s" % (
            pc(z, 4), fac(f), "F = A(P/A,g,i,N)(F/P,i,N)" if fut else "P = A(P/A,g,i,N)", money(x))
    return fn


def solve_rate(f, target, lo=1e-7, hi=1.0):
    """Interest rate i in (lo, hi) with f(i) = target (bisection on a monotone f), or NaN."""
    a, b = lo, hi
    fa, fb = f(a) - target, f(b) - target
    if fa * fb > 0:
        return float("nan")
    for _ in range(100):
        m = (a + b) / 2
        fm = f(m) - target
        if fa * fm <= 0:
            b = m
        else:
            a, fa = m, fm
    return (a + b) / 2


def formula_recipes(am, rs, ns, pairs_ok, triples_ok, two_n_ok=False, three_n_ok=False, base=None):
    R = []

    U = [1]   # how many of the given dollar amounts the current recipe uses (more = more likely the real setup)

    def add(kind, title, fn):
        if len(R)>=40000: raise InputError("Search is too broad. Use a guided topic or remove unrelated inputs.")
        R.append((kind, title, fn, U[0]))

    ints = [int(n) for n in ns if n == int(n) and n > 1]
    ms = sorted(set(MSET) | set(ints))

    def ctx(i, n):
        return "@%s, N=%g" % (_ps(i), n)

    # ---- rate conversions
    U[0] = 0
    for r in rs:
        for m in ms:
            add("%", "Effective rate from nominal %s, m=%d" % (_ps(r), m),
                _cu(lambda r=r, m=m: (1 + r / m) ** m - 1,
                    lambda x, r=r, m=m: "i_e = (1 + r/m)^m - 1 = (1 + %s/%d)^%d - 1 = %s" % (_ps(r), m, m, pc(x, 4))))
            add("%", "Nominal rate from effective %s, m=%d" % (_ps(r), m),
                _cu(lambda r=r, m=m: m * ((1 + r) ** (1.0 / m) - 1),
                    lambda x, r=r, m=m: "r = m[(1+i_e)^(1/m) - 1] = %d[(1 + %s)^(1/%d) - 1] = %s" % (m, _ps(r), m, pc(x, 4))))
        add("%", "Continuous: effective rate from nominal %s" % _ps(r),
            _cu(lambda r=r: math.exp(r) - 1, lambda x, r=r: "i_e = e^r - 1 = e^%s - 1 = %s" % (_ps(r), pc(x, 4))))
        add("%", "Continuous: nominal rate from effective %s" % _ps(r),
            _cu(lambda r=r: math.log(1 + r), lambda x, r=r: "r = ln(1 + i_e) = ln(1 + %s) = %s" % (_ps(r), pc(x, 4))))
        add("n", "Doubling time, compound @%s" % _ps(r),
            _cu(lambda r=r: math.log(2) / math.log(1 + r), lambda x, r=r: "N = ln2 / ln(1+i) = %s" % num(x)))
        for m, k in ((2, 1), (4, 1), (12, 1), (4, 2), (12, 4), (12, 2), (12, 6), (365, 52)):
            add("%", "Rate per payment period: r=%s, m=%d, k=%d" % (_ps(r), m, k),
                _cu(lambda r=r, m=m, k=k: (1 + r / m) ** (m / float(k)) - 1,
                    lambda x, r=r, m=m, k=k: "i = (1 + r/m)^(m/k) - 1 = (1 + %s/%d)^(%d/%d) - 1 = %s" % (_ps(r), m, m, k, pc(x, 4))))
        for g in rs:
            if g != r:
                add("%", "Growth-adjusted rate i° (i=%s, g=%s)" % (_ps(r), _ps(g)),
                    _cu(lambda r=r, g=g: I0(r, g),
                        lambda x, r=r, g=g: "i° = (1+i)/(1+g) - 1 = (1+%s)/(1+%s) - 1 = %s" % (_ps(r), _ps(g), pc(x, 5))))

    # ---- the factors themselves
    for i in rs:
        for n in ns:
            for nm in FUNS:
                add("f", "Factor (%s, %s, N=%g)" % (FLBL[nm], _ps(i), n), _facfn(nm, i, n))

    # ---- one dollar amount
    U[0] = 1
    SINGLE = (("F given P", ("FP",)), ("P given F", ("PF",)), ("A given F", ("AF",)), ("F given A", ("FA",)),
              ("A given P", ("AP",)), ("P given A", ("PA",)), ("A given G", ("AG",)),
              ("P given G", ("AG", "PA")), ("F given G", ("AG", "FA")))
    for X in am:
        xs = money(X)
        for i in rs:
            add("$", "Capitalized value A/i  [%s @%s]" % (xs, _ps(i)),
                _cu(lambda X=X, i=i: X / i, lambda x, X=X, i=i: "P = A/i = %s / %s = %s" % (money(X), _ps(i), money(x))))
            for n in ns:
                c = ctx(i, n)
                for lab, fl in SINGLE:
                    add("$", "%s  [%s %s]" % (lab, xs, c), mk([(1, X, [(nm, i, n) for nm in fl])]))
                add("$", "Simple interest F=P(1+iN)  [%s %s]" % (xs, c),
                    _cu(lambda X=X, i=i, n=n: X * (1 + i * n),
                        lambda x, X=X, i=i, n=n: "F = P(1 + iN) = %s(1 + %s x %g) = %s" % (money(X), _ps(i), n, money(x))))
                for k in ns:
                    if k != n:
                        add("$", "P given A, %g payments after a delay of %g  [%s @%s]" % (n, k, xs, _ps(i)),
                            mk([(1, X, [("PA", i, n), ("PF", i, k)])]))
                for g in rs:
                    if g != i:
                        add("$", "P, geometric gradient  [A=%s, i=%s, g=%s, N=%g]" % (xs, _ps(i), _ps(g), n), _geo(X, i, g, n, False))
                        add("$", "F, geometric gradient  [A=%s, i=%s, g=%s, N=%g]" % (xs, _ps(i), _ps(g), n), _geo(X, i, g, n, True))
            for k in ns:
                for N_ in ns:
                    if k < N_ and k == int(k) and N_ == int(N_) and int(N_) % int(k) == 0:
                        add("$", "F, payment every %g periods for %g  [%s @%s]" % (k, N_, xs, _ps(i)),
                            mk([(1, X, [("AF", i, k), ("FA", i, N_)])]))
                        add("$", "PW, payment every %g periods for %g  [%s @%s]" % (k, N_, xs, _ps(i)),
                            mk([(1, X, [("AF", i, k), ("PA", i, N_)])]))

    # ---- one amount: extra recipes (annuity due, depreciation, nominal compounding, bonds from a coupon rate, balancing)
    for X in am:
        xs = money(X)
        for i in rs:
            for n in ns:
                if n == int(n) and n > 1:
                    add("$", "P of annuity with first payment NOW (t=0..N-1)  [%s %s]" % (xs, ctx(i, n)),
                        mk([(1, X, []), (1, X, [("PA", i, n - 1)])]))
                    add("$", "F at t=N of annuity with first payment NOW  [%s %s]" % (xs, ctx(i, n)),
                        mk([(1, X, [("FA", i, n), ("FP", i, 1)])]))
                for m in MSET:
                    add("$", "F = P(1+r/m)^(mN), nominal %s compounded m=%d, %g years  [%s]" % (_ps(i), m, n, xs),
                        _cu(lambda X=X, i=i, m=m, n=n: X * (1 + i / m) ** (m * n),
                            lambda x, X=X, i=i, m=m, n=n: "F = %s(1 + %s/%d)^(%d x %g) = %s" % (money(X), _ps(i), m, m, n, money(x))))
                    add("$", "P = F/(1+r/m)^(mN), nominal %s compounded m=%d, %g years  [%s]" % (_ps(i), m, n, xs),
                        _cu(lambda X=X, i=i, m=m, n=n: X / (1 + i / m) ** (m * n),
                            lambda x, X=X, i=i, m=m, n=n: "P = %s / (1 + %s/%d)^(%d x %g) = %s" % (money(X), _ps(i), m, m, n, money(x))))
                if 0 < i < 1:
                    add("$", "Declining-balance book value P(1-d)^n  [P=%s, d=%s, n=%g]" % (xs, _ps(i), n),
                        _cu(lambda X=X, d=i, n=n: X * (1 - d) ** n,
                            lambda x, X=X, d=i, n=n: "BV = P(1-d)^n = %s(1 - %s)^%g = %s" % (money(X), _ps(d), n, money(x))))
                    add("$", "Declining-balance charge in year n  d x P(1-d)^(n-1)  [P=%s, d=%s, n=%g]" % (xs, _ps(i), n),
                        _cu(lambda X=X, d=i, n=n: X * d * (1 - d) ** (n - 1),
                            lambda x, X=X, d=i, n=n: "D(n) = d x BV(n-1) = %s x %s(1 - %s)^%g = %s" % (_ps(d), money(X), _ps(d), n - 1, money(x))))
                for c in rs:
                    if c != i and n == int(n) and n > 1:
                        add("$", "Bond price: face %s, coupon rate %s/period, market %s, %g coupons (1st at end of period 1)" % (xs, _ps(c), _ps(i), n),
                            mk([(1, X * c, [("PA", i, n)]), (1, X, [("PF", i, n)])]))
                        add("$", "Bond price: face %s, coupon rate %s/period, market %s, %g coupons (1st coupon NOW)" % (xs, _ps(c), _ps(i), n),
                            mk([(1, X * c, []), (1, X * c, [("PA", i, n - 1)]), (1, X, [("PF", i, n - 1)])]))
                        add("$", "Bond coupon per period: face %s x coupon rate %s" % (xs, _ps(c)),
                            _cu(lambda X=X, c=c: X * c, lambda x, X=X, c=c: "C = %s x %s = %s" % (money(X), _ps(c), money(x))))
    if three_n_ok:
        # education-fund style: deposits for n1 periods (t=1..n1) fund n2 withdrawals of X, the first at t = k+1
        for X in am:
            for i in rs:
                for n1 in ns:
                    for n2 in ns:
                        for k in ns:
                            if k >= n1:
                                add("$", "Deposit A for %g periods to fund %g withdrawals of %s starting t=%g  @%s" % (n1, n2, money(X), k + 1, _ps(i)),
                                    _cu(lambda X=X, i=i, n1=n1, n2=n2, k=k: X * PA(i, n2) * PF(i, k) / PA(i, n1),
                                        lambda x, X=X, i=i, n1=n1, n2=n2, k=k: "A(P/A,%s,%g) = %s(P/A,%s,%g)(P/F,%s,%g)  ->  A = %s" % (
                                            _ps(i), n1, money(X), _ps(i), n2, _ps(i), k, money(x))))

    # ---- two amounts
    U[0] = 2
    if pairs_ok:
        PAIRS = (
            ("PW: first cost %s, annual benefit %s %s", lambda X, Y, i, n: [(-1, X, []), (1, Y, [("PA", i, n)])]),
            ("AW: first cost %s, annual benefit %s %s", lambda X, Y, i, n: [(-1, X, [("AP", i, n)]), (1, Y, [])]),
            ("Capital recovery: price %s, salvage %s %s", lambda X, Y, i, n: [(1, X, [("AP", i, n)]), (-1, Y, [("AF", i, n)])]),
            ("Max price: savings %s/yr, salvage %s %s", lambda X, Y, i, n: [(1, X, [("PA", i, n)]), (1, Y, [("PF", i, n)])]),
        )
        for a in range(len(am)):
            for b in range(len(am)):
                if a == b:
                    continue
                X, Y = am[a], am[b]
                xs, ys = money(X), money(Y)
                for i in rs:
                    for n in ns:
                        for lab, bld in PAIRS:
                            add("$", lab % (xs, ys, ctx(i, n)), mk(bld(X, Y, i, n)))
                    add("$", "Perpetuity + first cost: %s + %s / %s" % (ys, xs, _ps(i)),
                        _cu(lambda X=X, Y=Y, i=i: Y + X / i,
                            lambda x, X=X, Y=Y, i=i: "PW = first cost + A/i = %s + %s/%s = %s" % (money(Y), money(X), _ps(i), money(x))))
                    add("n", "Periods N from P=%s, F=%s @%s" % (xs, ys, _ps(i)),
                        _cu(lambda X=X, Y=Y, i=i: math.log(Y / X) / math.log(1 + i),
                            lambda x, X=X, Y=Y, i=i: "N = ln(F/P)/ln(1+i) = %s" % num(x)))
                for n in ns:
                    add("%", "Rate i from P=%s, F=%s, N=%g" % (xs, ys, n),
                        _cu(lambda X=X, Y=Y, n=n: (Y / X) ** (1.0 / n) - 1,
                            lambda x, X=X, Y=Y, n=n: "i = (F/P)^(1/N) - 1 = (%s/%s)^(1/%g) - 1 = %s" % (money(Y), money(X), n, pc(x, 4))))
                    add("$", "Straight-line depreciation per year (P=%s, S=%s, N=%g)" % (xs, ys, n),
                        _cu(lambda X=X, Y=Y, n=n: (X - Y) / n,
                            lambda x, X=X, Y=Y, n=n: "D = (P - S)/N = (%s - %s)/%g = %s" % (money(X), money(Y), n, money(x))))
                    add("%", "Declining-balance rate d (P=%s, S=%s, N=%g)" % (xs, ys, n),
                        _cu(lambda X=X, Y=Y, n=n: 1 - (Y / X) ** (1.0 / n),
                            lambda x, X=X, Y=Y, n=n: "d = 1 - (S/P)^(1/N) = %s" % pc(x, 4)))
                    for nn in ns:
                        if nn < n:
                            add("$", "Straight-line book value after %g yrs (P=%s, S=%s, life %g)" % (nn, xs, ys, n),
                                _cu(lambda X=X, Y=Y, n=n, nn=nn: X - nn * (X - Y) / n,
                                    lambda x, X=X, Y=Y, n=n, nn=nn: "BV = P - n(P-S)/N = %s - %g(%s - %s)/%g = %s" % (money(X), nn, money(X), money(Y), n, money(x))))
                            add("%", "Declining-balance d matching straight-line at year %g (P=%s, S=%s, life %g)" % (nn, xs, ys, n),
                                _cu(lambda X=X, Y=Y, n=n, nn=nn: 1 - ((X - nn * (X - Y) / n) / X) ** (1.0 / nn),
                                    lambda x, X=X, Y=Y, n=n, nn=nn: "P(1-d)^%g = P - %g(P-S)/%g  ->  d = %s" % (nn, nn, n, pc(x, 4))))
                add("n", "Simple payback: first cost %s / annual saving %s" % (xs, ys),
                    _cu(lambda X=X, Y=Y: X / Y, lambda x, X=X, Y=Y: "Payback = %s / %s = %s periods" % (money(X), money(Y), num(x))))
                for i in rs:
                    for n in ns:
                        c = ctx(i, n)
                        for sg, word in ((1, "increasing"), (-1, "decreasing")):
                            add("$", "Arithmetic gradient PW: A'=%s, G=%s %s %s" % (xs, ys, word, c),
                                mk([(1, X, [("PA", i, n)]), (sg, Y, [("AG", i, n), ("PA", i, n)])]))
                            add("$", "Arithmetic gradient FW: A'=%s, G=%s %s %s" % (xs, ys, word, c),
                                mk([(1, X, [("FA", i, n)]), (sg, Y, [("AG", i, n), ("FA", i, n)])]))
                            add("$", "Arithmetic gradient A_total = A' %s G(A/G): A'=%s, G=%s %s" % ("+" if sg > 0 else "-", xs, ys, c),
                                mk([(1, X, []), (sg, Y, [("AG", i, n)])]))
                        add("$", "Bond price: face %s, coupon %s/period %s (1st coupon end of period 1)" % (xs, ys, c),
                            mk([(1, Y, [("PA", i, n)]), (1, X, [("PF", i, n)])]))
                        if n == int(n) and n > 1:
                            add("$", "Bond price: face %s, coupon %s/period %s (1st coupon NOW, %g coupons)" % (xs, ys, c, n),
                                mk([(1, Y, []), (1, Y, [("PA", i, n - 1)]), (1, X, [("PF", i, n - 1)])]))
                        add("$", "Deposits A to reach F=%s with %s invested now %s" % (xs, ys, c),
                            mk([(1, X, [("AF", i, n)]), (-1, Y, [("FP", i, n), ("AF", i, n)])]))
                        add("$", "Perpetuity with a cost %s every %g periods + first cost %s @%s" % (ys, n, xs, _ps(i)),
                            _cu(lambda X=X, Y=Y, i=i, n=n: X + Y * AF(i, n) / i,
                                lambda x, X=X, Y=Y, i=i, n=n: "PW = %s + %s(A/F,%s,%g)/%s = %s" % (money(X), money(Y), _ps(i), n, _ps(i), money(x))))
                    if Y > X * i:
                        add("n", "Exact periods to repay loan %s at %s/period  @%s  (NOT rounded - see next)" % (xs, ys, _ps(i)),
                            _cu(lambda X=X, Y=Y, i=i: -math.log(1 - X * i / Y) / math.log(1 + i),
                                lambda x, X=X, Y=Y, i=i: "N = -ln(1 - P i/A)/ln(1+i) = %s  (a fraction means one more, smaller payment)" % num(x)))
                        add("n", "Number of payments to repay loan %s at %s/period, ROUNDED UP  @%s" % (xs, ys, _ps(i)),
                            _cu(lambda X=X, Y=Y, i=i: float(math.ceil(-math.log(1 - X * i / Y) / math.log(1 + i) - 1e-9)),
                                lambda x, X=X, Y=Y, i=i: "N = ceil(-ln(1 - P i/A)/ln(1+i)) = %d payments" % x))
                        add("$", "Last (smaller) loan payment: loan %s, payment %s  @%s" % (xs, ys, _ps(i)),
                            _cu(lambda X=X, Y=Y, i=i: (lambda nf: (X - Y * PA(i, nf)) * (1 + i) ** (nf + 1))(
                                int(math.floor(-math.log(1 - X * i / Y) / math.log(1 + i)))),
                                lambda x, X=X, Y=Y, i=i: "Last = [P - A(P/A,i,N_full)](1+i)^(N_full+1) = %s" % money(x)))
                    if two_n_ok:
                        for n1 in ns:
                            for n2 in ns:
                                if n1 < n2:
                                    add("$", "PW of two lump sums: %s at t=%g and %s at t=%g  @%s" % (xs, n1, ys, n2, _ps(i)),
                                        mk([(1, X, [("PF", i, n1)]), (1, Y, [("PF", i, n2)])]))
                                    add("$", "Value at t=%g of two lump sums: %s at t=%g grown forward + %s at t=%g  @%s" % (n2, xs, n1, ys, n2, _ps(i)),
                                        mk([(1, X, [("FP", i, n2 - n1)]), (1, Y, [])]))
                                    for m in MSET:
                                        add("$", "PW of two lump sums, nominal %s compounded m=%d: %s at yr %g, %s at yr %g" % (_ps(i), m, xs, n1, ys, n2),
                                            _cu(lambda X=X, Y=Y, i=i, m=m, n1=n1, n2=n2: X / (1 + i / m) ** (m * n1) + Y / (1 + i / m) ** (m * n2),
                                                lambda x, X=X, Y=Y, i=i, m=m, n1=n1, n2=n2: "i_e = (1+%s/%d)^%d - 1 = %s ;  PW = %s/(1+i_e)^%g + %s/(1+i_e)^%g = %s" % (
                                                    _ps(i), m, m, pc((1 + i / m) ** m - 1, 4), money(X), n1, money(Y), n2, money(x))))
                                add("$", "PW of two payment rows: %s for %g periods, then %s for %g periods  @%s" % (xs, n1, ys, n2, _ps(i)),
                                    mk([(1, X, [("PA", i, n1)]), (1, Y, [("PA", i, n2), ("PF", i, n1)])]))
                                if 1 <= n1 < n2 and n1 == int(n1) and n2 == int(n2) and int(n2)%int(n1)==0:
                                    reps = int(n2 // n1)
                                    add("$", "PW over study period %g, repeating every %g: first cost %s, annual %s  @%s" % (n2, n1, xs, ys, _ps(i)),
                                        _cu(lambda X=X, Y=Y, i=i, n1=n1, reps=reps: (-X + Y * PA(i, n1)) * sum(PF(i, r * n1) for r in range(reps)),
                                            lambda x, X=X, Y=Y, i=i, n1=n1, reps=reps: "PW = [-%s + %s(P/A,%s,%g)] x [1 + (P/F at each renewal)], %d cycles = %s" % (
                                                money(X), money(Y), _ps(i), n1, reps, money(x))))

    # ---- multi-step chains (two-part exam questions); only when the boxes are small
    if len(am) <= 4 and len(ns) <= 6 and len(rs) <= 8:
        U[0] = 1
        for X in am:
            xs = money(X)
            for i in rs:
                for g in rs:
                    if g == i:
                        continue
                    for n in ns:
                        for w in ns:
                            # geometric deposits -> F at last deposit -> uniform withdrawals for w periods
                            add("$", "Geometric deposits (A=%s, g=%s, %g yrs) -> F -> %g equal withdrawals  @%s" % (xs, _ps(g), n, w, _ps(i)),
                                _cu(lambda X=X, i=i, g=g, n=n, w=w: X * PAg(i, g, n) * FP(i, n) * AP(i, w),
                                    lambda x, X=X, i=i, g=g, n=n, w=w: "F = A(P/A,g,i,N)(F/P,i,N) = %s ;  A_w = F(A/P,%s,%g) = %s" % (
                                        money(X * PAg(i, g, n) * FP(i, n)), _ps(i), w, money(x))))
        U[0] = 2
        for a in range(len(am)):
            for b in range(len(am)):
                if a == b:
                    continue
                X, Y = am[a], am[b]
                xs, ys = money(X), money(Y)
                for i in rs:
                    for n1 in ns:
                        for n2 in ns:
                            # perpetuity with periodic cost, then recovered over n2 periods
                            add("$", "[%s + %s every %g periods, forever] spread over %g periods (A/P)  @%s" % (xs, ys, n1, n2, _ps(i)),
                                _cu(lambda X=X, Y=Y, i=i, n1=n1, n2=n2: (X + Y * AF(i, n1) / i) * AP(i, n2),
                                    lambda x, X=X, Y=Y, i=i, n1=n1, n2=n2: "PW = %s + %s(A/F,%s,%g)/%s = %s ;  A = PW(A/P,%s,%g) = %s" % (
                                        money(X), money(Y), _ps(i), n1, _ps(i), money(X + Y * AF(i, n1) / i), _ps(i), n2, money(x))))
                            for sg, word in ((1, "increasing"), (-1, "decreasing")):
                                # arithmetic deposits for n1 periods, grown to T = n2
                                if n2 > n1:
                                    Fg = lambda X=X, Y=Y, i=i, n1=n1, n2=n2, sg=sg: (X + sg * Y * AG(i, n1)) * FA(i, n1) * FP(i, n2 - n1)
                                    add("$", "Arithmetic deposits A'=%s, G=%s %s for %g periods, value at t=%g  @%s" % (xs, ys, word, n1, n2, _ps(i)),
                                        _cu(Fg, lambda x, X=X, Y=Y, i=i, n1=n1, n2=n2, sg=sg: "A_total = %s %s %s(A/G,%s,%g) ;  F = A_total(F/A)(F/P,%s,%g) = %s" % (
                                            money(X), "+" if sg > 0 else "-", money(Y), _ps(i), n1, _ps(i), n2 - n1, money(x))))
                                    for w in ns:
                                        if w < n2:
                                            add("$", "...then %g equal withdrawals ending at t=%g (A'=%s, G=%s %s, %g deposits)  @%s" % (w, n2, xs, ys, word, n1, _ps(i)),
                                                _cu(lambda Fg=Fg, i=i, w=w: Fg() * AF(i, w),
                                                    lambda x, Fg=Fg, i=i, w=w: "W = F(A/F,%s,%g) = %s(A/F) = %s" % (_ps(i), w, money(Fg()), money(x))))
                                # solve for the first flow A' of a gradient that is worth X today
                                for (nn, kk, how) in ((n1, n2, "N=%g, delay %g" % (n1, n2)),
                                                      (n2 - n1 + 1, n1 - 1, "first flow yr %g, last yr %g" % (n1, n2))):
                                    if nn >= 2 and kk >= 0 and nn == int(nn):
                                        add("$", "First flow A' of %s gradient (G=%s) worth %s today, %s  @%s" % (word, ys, xs, how, _ps(i)),
                                            _cu(lambda X=X, Y=Y, i=i, nn=nn, kk=kk, sg=sg: X / (PA(i, nn) * PF(i, kk)) - sg * Y * AG(i, nn),
                                                lambda x, X=X, Y=Y, i=i, nn=nn, kk=kk, sg=sg: "A_total = %s / [(P/A,%s,%g)(P/F,%s,%g)] ;  A' = A_total %s %s(A/G) = %s" % (
                                                    money(X), _ps(i), nn, _ps(i), kk, "-" if sg > 0 else "+", money(Y), money(x))))
                            for k in ns:
                                # row X for n1 payments after delay k, then row Y for n2 payments right after it
                                pw2 = lambda X=X, Y=Y, i=i, n1=n1, n2=n2, k=k: X * PA(i, n1) * PF(i, k) + Y * PA(i, n2) * PF(i, k + n1)
                                add("$", "PW: %s x %g (t=%g..%g) then %s x %g (t=%g..%g)  @%s" % (xs, n1, k + 1, k + n1, ys, n2, k + n1 + 1, k + n1 + n2, _ps(i)),
                                    _cu(pw2, lambda x, X=X, Y=Y, i=i, n1=n1, n2=n2, k=k: "P0 = %s(P/A,%s,%g)(P/F,%s,%g) + %s(P/A,%s,%g)(P/F,%s,%g) = %s" % (
                                        money(X), _ps(i), n1, _ps(i), k, money(Y), _ps(i), n2, _ps(i), k + n1, money(x))))
                                for T in ns:
                                    if T >= k + n1 + n2:
                                        add("$", "Value at t=%g of: %s x %g (from t=%g) then %s x %g  @%s" % (T, xs, n1, k + 1, ys, n2, _ps(i)),
                                            _cu(lambda pw2=pw2, i=i, T=T: pw2() * FP(i, T),
                                                lambda x, pw2=pw2, i=i, T=T: "F = P0(F/P,%s,%g) = %s(F/P) = %s" % (_ps(i), T, money(pw2()), money(x))))

    base = list(base if base is not None else rs)
    # ---- solve for the interest rate (answer choices are rates)
    U[0] = 2
    for a in range(len(am)):
        for b in range(len(am)):
            if a == b:
                continue
            X, Y = am[a], am[b]
            for n in ns:
                if X > 0 and Y > 0:
                    add("%", "Rate i so that %s/yr for %g yrs is worth %s today (P/A)" % (money(Y), n, money(X)),
                        _cu(lambda X=X, Y=Y, n=n: solve_rate(lambda r: Y * PA(r, n), X),
                            lambda x, X=X, Y=Y, n=n: "(P/A,i,%g) = %s/%s = %s  ->  i = %s" % (n, money(X), money(Y), _fn(X / Y), pc(x, 4))))
                    add("%", "Rate i so that %s/yr for %g yrs grows to %s (F/A)" % (money(Y), n, money(X)),
                        _cu(lambda X=X, Y=Y, n=n: solve_rate(lambda r: Y * FA(r, n), X),
                            lambda x, X=X, Y=Y, n=n: "(F/A,i,%g) = %s/%s  ->  i = %s" % (n, money(X), money(Y), pc(x, 4))))
            if len(am) <= 4:
                for d in range(len(am)):
                    if d in (a, b):
                        continue
                    Z = am[d]
                    for n in ns:
                        U[0] = 3
                        add("%", "Rate i: [%s now + %s/yr for %g yrs] grows to %s at t=%g" % (money(X), money(Y), n, money(Z), n),
                            _cu(lambda X=X, Y=Y, Z=Z, n=n: solve_rate(lambda r: (X + Y * PA(r, n)) * FP(r, n), Z),
                                lambda x, X=X, Y=Y, Z=Z, n=n: "%s = [%s + %s(P/A,i,%g)](F/P,i,%g)  ->  i = %s" % (money(Z), money(X), money(Y), n, n, pc(x, 4))))
                        add("%", "Rate i: %s now + %s/yr for %g yrs is worth %s today" % (money(X), money(Y), n, money(Z)),
                            _cu(lambda X=X, Y=Y, Z=Z, n=n: solve_rate(lambda r: X + Y * PA(r, n), Z),
                                lambda x, X=X, Y=Y, Z=Z, n=n: "%s = %s + %s(P/A,i,%g)  ->  i = %s" % (money(Z), money(X), money(Y), n, pc(x, 4))))
                        U[0] = 2

    # ---- rate per sub-period from an effective annual rate
    U[0] = 0
    for r in base:
        for m in MSET:
            add("%", "Rate per sub-period from EFFECTIVE annual %s, m=%d:  (1+i_e)^(1/m) - 1" % (_ps(r), m),
                _cu(lambda r=r, m=m: (1 + r) ** (1.0 / m) - 1,
                    lambda x, r=r, m=m: "i_sub = (1 + %s)^(1/%d) - 1 = %s" % (_ps(r), m, pc(x, 4))))
            add("%", "Rate per sub-period from NOMINAL %s, m=%d:  r/m" % (_ps(r), m),
                _cu(lambda r=r, m=m: r / m, lambda x, r=r, m=m: "i_sub = %s/%d = %s" % (_ps(r), m, pc(x, 4))))

    # ---- deposit now + another deposit later, value at a later year (per-period rate, or nominal r compounded m)
    if 2 <= len(am) <= 4:
        U[0] = 2
        for a in range(len(am)):
            for b in range(len(am)):
                if a == b:
                    continue
                X, Y = am[a], am[b]
                for n1 in ns:
                    for n2 in ns:
                        if n2 <= n1:
                            continue
                        for r in rs:
                            add("$", "Value at t=%g: %s now + %s at t=%g  @%s" % (n2, money(X), money(Y), n1, _ps(r)),
                                mk([(1, X, [("FP", r, n2)]), (1, Y, [("FP", r, n2 - n1)])]))
                        for r in base:
                            for m in MSET:
                                add("$", "Value at yr %g: %s now + %s at yr %g, nominal %s compounded m=%d" % (n2, money(X), money(Y), n1, _ps(r), m),
                                    _cu(lambda X=X, Y=Y, r=r, m=m, n1=n1, n2=n2: X * (1 + r / m) ** (m * n2) + Y * (1 + r / m) ** (m * (n2 - n1)),
                                        lambda x, X=X, Y=Y, r=r, m=m, n1=n1, n2=n2: "F = %s(1+%s/%d)^%g + %s(1+%s/%d)^%g = %s" % (
                                            money(X), _ps(r), m, m * n2, money(Y), _ps(r), m, m * (n2 - n1), money(x))))

    # ---- payments at a different frequency than the compounding (nominal r compounded m, k payments a year, n years)
    KS = (1, 2, 4, 12)
    U[0] = 1
    for X in am:
        for r in base:
            for m in MSET:
                for k in KS:
                    for n in ns:
                        ik = (1 + r / m) ** (m / float(k)) - 1
                        add("$", "PW of %s paid %d times a year for %g yrs, %s compounded m=%d" % (money(X), k, n, _ps(r), m),
                            _cu(lambda X=X, ik=ik, n=n, k=k: X * PA(ik, n * k),
                                lambda x, X=X, ik=ik, n=n, k=k, r=r, m=m: "i per payment = (1+%s/%d)^(%d/%d) - 1 = %s ;  P = %s(P/A,%s,%g) = %s" % (
                                    _ps(r), m, m, k, pc(ik, 4), money(X), pc(ik, 4), n * k, money(x))))
    if 2 <= len(am) <= 3:
        import itertools
        U[0] = len(am)
        for r in base:
            for m in (2, 4, 12):
                for ks in itertools.product((1, 2, 4, 12), repeat=len(am)):
                    for n in ns:
                        add("$", "SUM of PWs: %s paid %s times/yr, %g yrs, %s compounded m=%d" % (
                            " + ".join(money(x) for x in am), "/".join(str(k) for k in ks), n, _ps(r), m),
                            _cu(lambda ks=ks, r=r, m=m, n=n: sum(x * PA((1 + r / m) ** (m / float(k)) - 1, n * k) for x, k in zip(am, ks)),
                                lambda x, ks=ks, r=r, m=m, n=n: " + ".join("%s(P/A,%s,%g)" % (money(a_), pc((1 + r / m) ** (m / float(k)) - 1, 4), n * k)
                                                                          for a_, k in zip(am, ks)) + " = " + money(x)))

    # ---- two payment rows given by first/last year (gaps allowed), valued at any time T
    if 2 <= len(am) <= 3 and len(ns) <= 7:
        U[0] = 2
        srt = sorted(set(ns))
        for a in range(len(am)):
            for b in range(len(am)):
                if a == b:
                    continue
                X, Y = am[a], am[b]
                for s1 in srt:
                    for e1 in srt:
                        if e1 <= s1:
                            continue
                        for s2 in srt:
                            if s2 <= e1:
                                continue
                            for e2 in srt:
                                if e2 <= s2:
                                    continue
                                for T in srt:
                                    for i in rs:
                                        n1, n2 = e1 - s1 + 1, e2 - s2 + 1
                                        add("$", "Value at t=%g: %s for yrs %g-%g + %s for yrs %g-%g  @%s" % (T, money(X), s1, e1, money(Y), s2, e2, _ps(i)),
                                            _cu(lambda X=X, Y=Y, i=i, s1=s1, n1=n1, s2=s2, n2=n2, T=T:
                                                (X * PA(i, n1) * (1 + i) ** (-(s1 - 1)) + Y * PA(i, n2) * (1 + i) ** (-(s2 - 1))) * (1 + i) ** T,
                                                lambda x, X=X, Y=Y, i=i, s1=s1, n1=n1, s2=s2, n2=n2, T=T:
                                                "[%s(P/A,%s,%g)(P/F,%g) + %s(P/A,%s,%g)(P/F,%g)] x (F/P,%g) = %s" % (
                                                    money(X), _ps(i), n1, s1 - 1, money(Y), _ps(i), n2, s2 - 1, T, money(x))))

    # ---- more exam chains: partial-year deposits, quarterly gradient -> growing annual withdrawals, perpetuity -> gradient
    if len(am) <= 4 and len(ns) <= 6:
        U[0] = 1
        for X in am:
            for r in base:
                for m in (4, 12):
                    isub = r / m
                    ie = (1 + isub) ** m - 1
                    for q in range(1, m):
                        yr = X * FA(isub, q) * (1 + isub) ** (m - q)   # one year of deposits valued at year end
                        for n in ns:
                            Fn = yr * FA(ie, n)
                            add("$", "%s deposited in the first %d of %d periods each year, %g yrs, %s compounded m=%d -> F at end" % (money(X), q, m, n, _ps(r), m),
                                _cu(lambda Fn=Fn: Fn, lambda x, yr=yr, ie=ie, n=n, q=q, isub=isub, m=m: "year value = A(F/A,%s,%d)(1+i)^%d = %s ;  F = that x (F/A, i_e=%s, %g) = %s" % (
                                    pc(isub, 4), q, m - q, money(yr), pc(ie, 4), n, money(x))))
                            for T in ns:
                                FT = Fn * (1 + ie) ** T
                                add("$", "...then left to grow %g more yrs (%s x %d/%d periods, %g yrs)" % (T, money(X), q, m, n),
                                    _cu(lambda FT=FT: FT, lambda x, Fn=Fn, ie=ie, T=T: "F = %s(F/P, %s, %g) = %s" % (money(Fn), pc(ie, 4), T, money(x))))
                                for w in ns:
                                    add("$", "...then %g equal withdrawals per sub-period (%s x %d/%d, %g yrs, grow %g)" % (w, money(X), q, m, n, T),
                                        _cu(lambda FT=FT, isub=isub, w=w: FT * AP(isub, w),
                                            lambda x, FT=FT, isub=isub, w=w: "W = %s(A/P,%s,%g) = %s" % (money(FT), pc(isub, 4), w, money(x))))
        U[0] = 2
        for a in range(len(am)):
            for b in range(len(am)):
                if a == b:
                    continue
                X, Y = am[a], am[b]
                for r in base:
                    for m in (4, 12):
                        isub = r / m
                        ie = (1 + isub) ** m - 1
                        for n in ns:
                            F = (X + Y * AG(isub, n)) * FA(isub, n)
                            add("$", "Gradient deposits A'=%s, G=%s per period, %g deposits, %s compounded m=%d -> F" % (money(X), money(Y), n, _ps(r), m),
                                _cu(lambda F=F: F, lambda x, X=X, Y=Y, isub=isub, n=n: "A_total = %s + %s(A/G,%s,%g) ;  F = A_total(F/A,%s,%g) = %s" % (
                                    money(X), money(Y), pc(isub, 4), n, pc(isub, 4), n, money(x))))
                            for g in base:
                                if g == r:
                                    continue
                                for w in ns:
                                    add("$", "...then %g YEARLY withdrawals growing %s (gradient deposits %s, G=%s, %g periods)" % (w, _ps(g), money(X), money(Y), n),
                                        _cu(lambda F=F, ie=ie, g=g, w=w: F / PAg(ie, g, w),
                                            lambda x, F=F, ie=ie, g=g, w=w: "i_e = %s ;  X = F/(P/A,g,i_e,%g) = %s/%s = %s" % (
                                                pc(ie, 4), w, money(F), _fn(PAg(ie, g, w)), money(x))))
        U[0] = 3
        for a in range(len(am)):
            for b in range(len(am)):
                for d in range(len(am)):
                    if len({a, b, d}) < 3:
                        continue
                    X, Y, Z = am[a], am[b], am[d]
                    for i in rs:
                        for k in ns:
                            if not i: continue
                            PW = X + Y * AF(i, k) / i
                            for n in ns:
                                add("$", "First amount A of increasing gradient (G=%s, %g yrs) that recovers [%s + %s every %g yrs forever]  @%s" % (
                                    money(Z), n, money(X), money(Y), k, _ps(i)),
                                    _cu(lambda PW=PW, Z=Z, i=i, n=n: PW / PA(i, n) - Z * AG(i, n),
                                        lambda x, PW=PW, Z=Z, i=i, n=n: "PW = %s ;  A = PW/(P/A,%s,%g) - %s(A/G) = %s" % (money(PW), _ps(i), n, money(Z), money(x))))

    # ---- three amounts
    U[0] = 3
    if triples_ok:
        TRIPS = (
            ("PW: first cost %s, annual benefit %s, salvage %s %s",
             lambda X, Y, Z, i, n: [(-1, X, []), (1, Y, [("PA", i, n)]), (1, Z, [("PF", i, n)])]),
            ("AW: first cost %s, annual benefit %s, salvage %s %s",
             lambda X, Y, Z, i, n: [(-1, X, [("AP", i, n)]), (1, Y, []), (1, Z, [("AF", i, n)])]),
            ("PW: first cost %s, benefit %s/yr, cost %s/yr %s",
             lambda X, Y, Z, i, n: [(-1, X, []), (1, Y, [("PA", i, n)]), (-1, Z, [("PA", i, n)])]),
            ("AW: first cost %s, benefit %s/yr, cost %s/yr %s",
             lambda X, Y, Z, i, n: [(-1, X, [("AP", i, n)]), (1, Y, []), (-1, Z, [])]),
        )
        L = len(am)
        for a in range(L):
            for b in range(L):
                for d in range(L):
                    if a == b or a == d or b == d:
                        continue
                    X, Y, Z = am[a], am[b], am[d]
                    for i in rs:
                        for n in ns:
                            for lab, bld in TRIPS:
                                add("$", lab % (money(X), money(Y), money(Z), ctx(i, n)), mk(bld(X, Y, Z, i, n)))

    # ---- the amounts as a cash-flow stream
    U[0] = len(am)
    if 2 <= len(am) <= 12:
        for i in rs:
            parts = [(1, c, [("PF", i, t)] if t > 0 else []) for t, c in enumerate(am)]
            add("$", "PW of your amounts as cash flows at t=0,1,2,... @%s" % _ps(i), mk(parts))
    return R


class CFDiagram:
    """Cash flow diagram: up arrow = receive, down arrow = pay; optional rate of each period
    and a marked time T (dashed green line)."""
    HEIGHT = 262

    def __init__(self, cf, rates=None, mark=None, upto=0):
        self.cf = list(cf)
        self.rates = list(rates or [])
        self.mark = mark
        self.n = max(len(self.cf) - 1, int(upto or 0), int(mark or 0), len(self.rates), 1)

def a_nomfv(v):
    return {"F": {"P", "r", "m", "yrs"}, "P": {"F", "r", "m", "yrs"}}[v["solve"][0]]


def c_nomfv(v):
    P, F, r, m, yrs = v["P"], v["F"], v["r"], v["m"], v["yrs"]
    if m <= 0 or yrs < 0:
        raise InputError("Compounding periods per year must be above 0 and the time cannot be negative.")
    i, n = r / m, m * yrs
    ear = (1 + i) ** m - 1
    outs = [O("Nominal annual rate, r", pc(r, 4)), O("Rate per compounding period  i = r/m", pc(i, 5)),
            O("Number of periods  N = m x years", "%g" % n)]
    if v["solve"][0] == "F":
        f = FP(i, n)
        outs += [O("(F/P, i, N)", "%.5f" % f), K("Future amount  F = P(F/P,i,N) = P(1+i)^N", money(P * f)),
                 O("Interest earned  F - P", money(P * f - P))]
    else:
        f = PF(i, n)
        outs += [O("(P/F, i, N)", "%.5f" % f), K("Present amount  P = F(P/F,i,N) = F/(1+i)^N", money(F * f))]
    outs += [H("Rates"), K("Nominal annual rate", pc(r, 4)), K("Effective annual rate  i_e = (1+r/m)^m - 1", pc(ear, 4))]
    return outs, None


reg("Basics", "Compound Interest with Nominal Rate", "F or P from a nominal rate, compounding frequency and years (also gives the EAR)",
    [Field("solve", "Solve for", opts=["F (future value)", "P (present value)"], kind="choice"),
     Field("P", "Present amount, P ($)", "100000"), Field("F", "Future amount, F ($)", "1000000"),
     Field("r", "Nominal annual rate, r (%)", "6", "pct"),
     Field("m", "Compounding periods per year, m", "4", hint="Monthly 12, quarterly 4, semi-annual 2, weekly 52, daily 365"),
     Field("yrs", "Time, in years", "5")],
    c_nomfv, "i = r/m      N = m x years      F = P(1+i)^N = P(F/P,i,N)      P = F/(1+i)^N = F(P/F,i,N)      i_e = (1+r/m)^m - 1",
    "Check: $100,000 at 6% compounded quarterly for 5 years -> F = 134,685.50, EAR 6.1364%.  "
    "TABLE mode needs i and N in the printed table (e.g. 1.5% x 20 quarters); otherwise the exact formula is used.",
    active=a_nomfv, kw="gic deposit accumulate discounting nominal effective")


# ---------- compare options by EAR ----------
def c_funds(v):
    rs, ms, P, yrs = v["rs"], v["ms"], v["P"], v["yrs"]
    if not rs or len(rs) != len(ms):
        raise InputError("Type one compounding number for every nominal rate (you have %d rates and %d m values)." % (len(rs), len(ms)))
    if any(m <= 0 for m in ms):
        raise InputError("Every compounding number m must be above 0.")
    ears = [(1 + r / m) ** m - 1 for r, m in zip(rs, ms)]
    hi = v["goal"].startswith("Highest")
    pick = max if hi else min
    best = pick(range(len(ears)), key=lambda k: ears[k])
    outs = [H("Effective annual rate (EAR) of each option")]
    for k, (r, m, e) in enumerate(zip(rs, ms, ears)):
        outs.append((K if k == best else O)("Option %d:  r = %s, m = %g" % (k + 1, pc(r, 3), m), pc(e, 3)))
    i, n = rs[best] / ms[best], ms[best] * yrs
    f = FP(i, n)
    outs += [H("Best option"),
             K("%s EAR  ->  Option %d" % ("Highest" if hi else "Lowest", best + 1), pc(ears[best], 3)),
             O("(F/P, i, N)   i = r/m = %s,  N = %g" % (pc(i, 5), n), "%.5f" % f),
             K("%s after %g years at the best option" % ("Value of the investment" if hi else "Amount owed", yrs), money(P * f))]
    rows = [[str(k + 1), pc(r, 3), "%g" % m, pc(r / m, 5), pc(e, 3), pc(e, 4), "<- best" if k == best else ""]
            for k, (r, m, e) in enumerate(zip(rs, ms, ears))]
    return outs, (["Option", "r", "m", "r/m", "EAR 3dp", "EAR 4dp", ""], rows)


reg("Basics", "Compare Nominal Rates (EAR)", "EAR of 2 or more offers (funds, banks) -> best one, then the value after N years",
    [Field("rs", "Nominal annual rates of the options (% list)", "8.5, 8.2, 8.7", "plist", wide=True),
     Field("ms", "Compounding periods per year for each (list)", "2, 365, 4", "list", wide=True,
           hint="Same order as the rates: semi-annual 2, quarterly 4, monthly 12, daily 365"),
     Field("goal", "Best option is the", opts=["Highest EAR (investing)", "Lowest EAR (borrowing)"], kind="choice"),
     Field("P", "Amount invested / borrowed, P ($)", "500000"), Field("yrs", "Years", "3")],
    c_funds, "EAR = (1 + r/m)^m - 1          value after N years = P(1 + r/m)^(m x N)",
    "Check: 8.5% semi-annual 8.681%, 8.2% daily 8.545%, 8.7% quarterly 8.988% (best); $500,000 for 3 years at the best one -> $647,300.23.",
    kw="ear funds banks loan compare best mutual")


# ---------- cash flow diagram ----------
def c_cfd(v):
    cf, upto = v["cf"], int(round(v["upto"]))
    if not cf:
        raise InputError("Enter the cash flows at t = 0, 1, 2, ...")
    rec = sum(c for c in cf if c > 0)
    pay = -sum(c for c in cf if c < 0)
    outs = [K("Net sum of the flows (no interest)", money(rec - pay)),
            O("Total received (up arrows)", money(rec)), O("Total paid (down arrows)", money(pay)),
            O("Periods drawn", "%d" % max(len(cf) - 1, upto)),
            N("Up arrow = you receive money, down arrow = you pay money. Copy the picture onto your answer sheet.")]
    rows = [[str(t), "Receive" if c > 0 else ("Pay" if c < 0 else "-"), "%.2f" % abs(c)] for t, c in enumerate(cf)]
    return outs, (["t", "Arrow", "Amount"], rows), CFDiagram(cf, upto=upto)


reg("Basics", "Cash Flow Diagram", "Draws the arrows for a list of receipts and payments (t = 0, 1, 2, ...)",
    [Field("cf", "Cash flows at t=0,1,2,... (list)", "1000, -4000, -4000, 5000, 5000, 5000, -6000", "list", wide=True,
           hint="Receive = positive, pay = negative, no flow = 0"),
     Field("upto", "Show the axis up to period (0 = auto)", "7")],
    c_cfd, "", "Check (Tutorial 1 #4): receive 1,000 at t=0, pay 4,000 at t=1 and 2, receive 5,000 at t=3, 4, 5, pay 6,000 at t=6.",
    notable=True, kw="draw diagram arrows prepare")


# ---------- equal deposits to reach a goal ----------
def c_goal(v):
    F, P0, i, n = v["F"], v["P0"], v["i"], v["N"]
    fp, af = FP(i, n), AF(i, n)
    grow = P0 * fp
    need = F - grow
    return [O("(F/P, i, N)", fac(fp)), O("Today's deposit grows to  P(F/P,i,N)", money(grow)),
            O("Still needed from the deposits  F - P(F/P,i,N)", money(need)), O("(A/F, i, N)", fac(af)),
            K("Equal deposit each period  A = [F - P(F/P,i,N)](A/F,i,N)", money(need * af)),
            O("Check by present worth  [F(P/F,i,N) - P](A/P,i,N)", money((F * PF(i, n) - P0) * AP(i, n)))], None


reg("Basics", "Equal Deposits to Reach a Goal", "Goal in N years, some money today, equal end-of-period deposits: find the deposit",
    [Field("F", "Goal amount, F ($)", "25000"), Field("P0", "Amount deposited today, P ($)", "10000"),
     Field("i", "Interest rate per period, i (%)", "3", "pct"), Field("N", "Number of equal deposits, N", "5")],
    c_goal, "A = [F - P(F/P,i,N)] (A/F,i,N)      (the first deposit is at the END of period 1; the last is at time N)",
    "Check (Tutorial 3 #1): $25,000 goal, $10,000 today, 3%, 5 years -> about $2,525 per year.", kw="savings trip fund")


# ---------- annuity segments ----------
def c_segments(v):
    i, amts, ss, es, Ts = v["i"], v["amts"], v["ss"], v["es"], v["Ts"]
    if not amts or not (len(amts) == len(ss) == len(es)):
        raise InputError("Type the same number of amounts, first periods and last periods (you have %d / %d / %d)."
                         % (len(amts), len(ss), len(es)))
    segs = []
    for A, s, e in zip(amts, ss, es):
        s, e = int(round(s)), int(round(e))
        if s < 1 or e < s:
            raise InputError("Each segment needs  1 <= first period <= last period.")
        segs.append((A, s, e))
    rows, pw0 = [], 0.0
    for idx, (A, s, e) in enumerate(segs):
        n = e - s + 1
        at = A * PA(i, n)
        p0 = at * PFz(i, s - 1)
        pw0 += p0
        rows.append([str(idx + 1), "%.2f" % A, str(s), str(e), str(n), "%.5f" % PA(i, n), "%.2f" % at, "%.2f" % p0])
    outs = [H("Present worth"), K("PW at t = 0 (all segments)", money(pw0))]
    if Ts:
        outs.append(H("Value at the times you asked for"))
    for T in Ts:
        T = int(round(T))
        tot = sum(A * PA(i, e - s + 1) * mv(i, T - (s - 1)) for A, s, e in segs)
        outs.append(K("Net sum at time T = %d" % T, money(tot)))
    outs.append(N("Each segment: A(P/A,i,n) is its value ONE period before its first payment (time s-1); "
                  "then it is moved to time T with (F/P) or (P/F)."))
    return outs, (["Seg", "Amount", "From", "To", "n", "(P/A,i,n)", "Value at s-1", "PW at t=0"], rows)


reg("Basics", "Annuity Segments, Value at Time T", "Several level payment blocks (e.g. 50k for years 1-5, 70k for 6-10): PW and value at any time",
    [Field("i", "Interest rate per period, i (%)", "5", "pct"),
     Field("amts", "Payment of each block (list)", "10000, 20000", "list", wide=True),
     Field("ss", "First payment period of each block (list)", "6, 31", "list", wide=True),
     Field("es", "Last payment period of each block (list)", "20, 45", "list", wide=True),
     Field("Ts", "Times T where you want the value (list)", "2, 55", "list", wide=True, hint="T = 0 is the present worth")],
    c_segments, "Block value at s-1 = A(P/A,i,n),  n = last - first + 1      value at T = that x (F/P,i,T-(s-1))  or  (P/F,i,(s-1)-T)",
    "Checks: Tutorial 3 #2 -> 50,000 (yrs 1-5) + 70,000 (yrs 6-10) at 5% -> PW 453,931.91 (453,935.52 with tables).  "
    "Quiz 3 Q1 -> P2 = 142,623.28 with TABLES (142,619.08 exact); F55 = 1,893,291 with TABLES (answer key 1,893,298.30).", kw="deferred annuity two stage phonto net sum")


# ---------- net sum with varying rates ----------
def c_netsum(v):
    cf, rates, T = v["cf"], v["rates"], int(round(v["T"]))
    n = len(cf) - 1
    if n < 1:
        raise InputError("Enter at least two cash flows (t = 0 and t = 1).")
    if T < 0:
        raise InputError("T cannot be negative.")
    need = max(n, T)
    if len(rates) == 1:
        rates = rates * need
    if len(rates) < need:
        raise InputError("Type an interest rate for each of the %d periods (you typed %d). One rate alone is used for all periods."
                         % (need, len(rates)))
    tot, pw0, rows = 0.0, 0.0, []
    for t, c in enumerate(cf):
        f = 1.0
        if t <= T:
            for k in range(t, T):
                f *= 1 + rates[k]
        else:
            for k in range(T, t):
                f /= 1 + rates[k]
        d0 = 1.0
        for k in range(0, t):
            d0 /= 1 + rates[k]
        tot += c * f
        pw0 += c * d0
        if c != 0:
            rows.append([str(t), "%.2f" % c, "%.5f" % f, "%.2f" % (c * f)])
    outs = [K("Net sum at time T = %d" % T, money(tot)), O("Present worth at t = 0 (same rates)", money(pw0)),
            N("Flows before T are compounded forward through each period's own rate; flows after T are discounted back with the "
              "rates of the periods between T and the flow.")]
    return outs, (["t", "Cash flow", "Factor to T", "Value at T"], rows), CFDiagram(cf, rates[:need], mark=T)


reg("Basics", "Net Sum at Time T (varying rates)", "Cash flow diagram where every period has its own interest rate",
    [Field("cf", "Cash flows at t=0,1,2,... (list)", "-3000, 0, 0, 5000, 0, 0, 0, -3000, 6000", "list", wide=True,
           hint="Put 0 for periods with no arrow"),
     Field("rates", "Interest rate of period 1,2,3,... (% list)", "3, 3, 3, 7, 7, 7, 8, 8", "plist", wide=True,
           hint="Period k is between time k-1 and time k. Typing one rate uses it for every period."),
     Field("T", "Find the net sum at time T", "6")],
    c_netsum, "Value at T = sum of CF(t) x product of (1 + i_k) for t < T      and      CF(t) / product of (1 + i_k) for t > T",
    "Check (Quiz 2 Q2): defaults -> F6 = $4,475.56 (matches the quiz key).", notable=True, kw="various period interest rates cash flow diagram f6 f5")


# ---------- deposits to fund later withdrawals ----------
def c_fund(v):
    i, ds, de, W, ws, we = v["i"], int(round(v["ds"])), int(round(v["de"])), v["W"], int(round(v["ws"])), int(round(v["we"]))
    if ds < 1 or de < ds or we < ws or ws < 1:
        raise InputError("Each 'last period' must not be before its 'first period', and periods start at 1.")
    nd, nw = de - ds + 1, we - ws + 1
    pwW = W * PA(i, nw) * PFz(i, ws - 1)
    dep = PA(i, nd) * PFz(i, ds - 1)
    A = pwW / dep
    return [O("Withdrawals / deposits", "%d / %d" % (nw, nd)),
            O("(P/A, i, %d)  withdrawals" % nw, fac(PA(i, nw))), O("(P/F, i, %d)" % (ws - 1), fac(PFz(i, ws - 1))),
            O("PW of the withdrawals at t=0  W(P/A)(P/F)", money(pwW)),
            O("(P/A, i, %d)  deposits" % nd, fac(PA(i, nd))),
            K("Deposit each period  A = PW(withdrawals) / [(P/A,i,N_d)(P/F,i,s_d-1)]", money(A)),
            O("Balance right after the last deposit  A(F/A,i,N_d)", money(A * FA(i, nd)))], None


reg("Basics", "Deposits to Fund Later Withdrawals", "Equal deposits now, equal withdrawals later: find the deposit (education fund)",
    [Field("i", "Interest rate per period, i (%)", "5", "pct"),
     Field("ds", "First deposit at period", "1"), Field("de", "Last deposit at period", "10"),
     Field("W", "Withdrawal each period ($)", "30000"),
     Field("ws", "First withdrawal at period", "18"), Field("we", "Last withdrawal at period", "21")],
    c_fund, "PW(deposits) = PW(withdrawals):    A(P/A,i,N_d)(P/F,i,s_d-1) = W(P/A,i,N_w)(P/F,i,s_w-1)",
    "Check (Tutorial 3 #5): 30,000 at years 18-21, deposits years 1-10, 5% -> A is about $6,011.", kw="education fund john ella")


# ---------- capitalized cost and toll ----------
def c_capcost(v):
    C, M, i, n = v["C"], v["M"], v["i"], v["N"]
    cap = M / i
    pcost = C + cap
    toll = pcost * AP(i, n)
    return [O("Maintenance forever  A / i", money(cap)), K("Present cost  (construction + maintenance forever)", money(pcost)),
            O("(A/P, i, N)", fac(AP(i, n))), K("Toll each year to recover it in N years  A = PC(A/P,i,N)", money(toll)),
            O("Total tolls over N years (no interest)", money(toll * n))], None


reg("Capital & Rates", "Capitalized Cost & Toll Recovery", "Construction + endless maintenance = present cost, then the yearly toll to recover it",
    [Field("C", "Construction cost today, ($)", "100000000", hint="$100 million = 100000000  (or type 100*1000000)"),
     Field("M", "Maintenance every year, forever ($)", "800000"),
     Field("i", "Interest rate per year, i (%)", "5", "pct"), Field("N", "Years to recover the cost", "15")],
    c_capcost, "Present cost = C + M/i          Toll = Present cost x (A/P,i,N)",
    "Check (Tutorial 5 #2): $100M + $0.8M/yr at 5% -> present cost $116,000,000; toll over 15 years about $11.18 million per year.",
    kw="bypass toronto perpetuity")


# ---------- DBD rate matching SLD ----------
def c_dbmatch(v):
    P, S, N_, n = v["P"], v["S"], v["N"], v["n"]
    if P <= 0 or N_ <= 0 or n <= 0:
        raise InputError("Cost, life and the year must all be above 0.")
    sl = (P - S) / N_
    bv = P - n * sl
    if bv <= 0:
        raise InputError("The straight-line book value is zero or negative, so no declining-balance rate can match it.")
    d = 1 - (bv / P) ** (1.0 / n)
    return [O("SLD charge per year  (P - S)/N", money(sl)),
            K("SLD book value at end of year n   P - n(P-S)/N", money(bv)),
            K("DBD rate with the same book value   d = 1 - (BV/P)^(1/n)", pc(d, 4)),
            O("d as a decimal", "%.6f" % d), O("Check: P(1-d)^n", money(P * (1 - d) ** n))], None


reg("Other", "DBD Rate that Matches SLD", "Book value by straight-line, then the declining-balance rate that gives the same book value",
    [Field("P", "Purchase price, P ($)", "600000"), Field("S", "Salvage value, S ($)", "100000"),
     Field("N", "Useful life, N (years)", "10"), Field("n", "Year n where the book values match", "6")],
    c_dbmatch, "SLD: BV(n) = P - n(P-S)/N          DBD: BV(n) = P(1-d)^n  ->  d = 1 - (BV(n)/P)^(1/n)",
    "Check (Quiz 2 Q1): 600,000 / 100,000 / 10 yrs / year 6 -> BV 300,000 and d = 10.9101%.", notable=True, kw="windsor tool press")


# ---------- account with several kinds of flows ----------
def c_account(v):
    r, m, n, P0, A, B, k, F1, G = (v["r"], v["m"], int(round(v["N"])), v["P0"], v["A"], v["B"],
                                   int(round(v["k"])), v["F1"], v["G"])
    if m <= 0 or n < 1 or k < 1 or n % k:
        raise InputError("N must be a whole multiple of k (extra deposits every k periods, the last one at time N).")
    i = r / m
    fa = FA(i, n)
    p0 = P0 * FP(i, n)
    a_ = A * fa
    aeq = B * AF(i, k)
    b_ = aeq * fa
    f_ = F1 * fa
    ag = AG(i, n)
    g_ = G * ag * fa
    return [O("Rate per period  i = r/m", pc(i, 5)), O("(F/A, i, N)", fac(fa)),
            H("Money going in"),
            O("Starting balance  P(F/P,i,N)", money(p0)), O("Regular deposits  A(F/A,i,N)", money(a_)),
            O("Extra deposit paid every k periods as an equal amount  B(A/F,i,k)", money(aeq)),
            O("Extra deposits  B(A/F,i,k)(F/A,i,N)", money(b_)),
            H("Money going out (fees)"),
            O("Fee of the first period  F1 (F/A,i,N)", money(f_)),
            O("(A/G, i, N)", fac(ag)), O("Fee increase  G(A/G,i,N)(F/A,i,N)", money(g_)),
            H("Balance"), K("Balance at the end of period N", money(p0 + a_ + b_ - f_ - g_))], None


reg("Other", "Account: Deposits, Extras and Fees", "Start balance + monthly deposits + extra deposit every k months - growing monthly fee",
    [Field("r", "Nominal annual rate, r (%)", "6", "pct"), Field("m", "Compounding periods per year, m", "12"),
     Field("N", "Number of periods in total, N", "60"), Field("P0", "Starting balance at t=0 ($)", "3000"),
     Field("A", "Regular deposit every period ($)", "200"),
     Field("B", "Extra deposit amount ($)", "3000"), Field("k", "Extra deposit every k periods (last at N)", "6"),
     Field("F1", "Fee in period 1 ($)", "10"), Field("G", "Fee goes up by G each period ($)", "1")],
    c_account,
    "F = P(F/P,i,N) + A(F/A,i,N) + B(A/F,i,k)(F/A,i,N) - F1(F/A,i,N) - G(A/G,i,N)(F/A,i,N)\n"
    "B every k periods = B(A/F,i,k) every period.   Fee F1, F1+G, F1+2G ... = F1 + G(A/G,i,N)  as an equal yearly amount.",
    "Check (Tutorial 5 #5): defaults -> $49,800.34 (checked month by month; $49,801.45 with tables).", kw="kobe monthly management fee gradient")



def c_partial(v):
    X, r, m, q, n, T, w = v["X"], v["r"], int(round(v["m"])), int(round(v["q"])), v["n"], v["T"], v["w"]
    if not 1 <= q <= m:
        raise InputError("Deposits per year must be between 1 and m.")
    isub = r / m
    ie = (1 + isub) ** m - 1
    yr = X * FA(isub, q) * (1 + isub) ** (m - q)
    Fn = yr * FA(ie, n)
    FT = Fn * (1 + ie) ** T
    return [O("Rate per period  r/m", pc(isub, 4)), O("Effective annual rate  (1+r/m)^m - 1", pc(ie, 4)),
            O("One year's deposits at the last deposit  A(F/A,i,q)", money(X * FA(isub, q))),
            O("...moved to year end  x (1+i)^(m-q)", money(yr)),
            K("Balance after %g years of deposits" % n, money(Fn)),
            K("Balance after growing %g more years" % T, money(FT)),
            K("Equal withdrawal per period for %g periods" % w, money(FT * AP(isub, w)))], None


reg("Basics", "Deposits in Only Some Periods of Each Year", "e.g. deposits in Q1-Q3 but not Q4, for N years; then grow; then withdraw",
    [Field("X", "Deposit each time ($)", "3000"), Field("r", "Nominal annual rate, r (%)", "6", "pct"),
     Field("m", "Compounding periods per year, m", "4"), Field("q", "Deposits per year (the FIRST q periods)", "3"),
     Field("n", "Years of deposits", "15"), Field("T", "Then grow for this many more years", "20"),
     Field("w", "Then this many equal withdrawals (per period)", "80")],
    c_partial, "Year value = A(F/A,i,q)(1+i)^(m-q)     F = year value x (F/A,i_e,N)     then x(F/P,i_e,T), then x(A/P,i,w)",
    "Default = 2026 midterm Q12: 218,085.4 -> 717,645.5 -> 15,465.26.", kw="partial year quarters not every quarter holiday")

GROUPS_A = ["Assignment 1", "Assignment 2", "Assignment 3", "Assignment 4", "Assignment 5"]
GROUPS_Q = ["Quiz 1", "Quiz 2", "Quiz 3", "Quiz 4", "Quiz 5"]


class Question:
    def __init__(self, group, label, calc, text, preset=None, tip="", check=""):
        self.group, self.label, self.calc_title = group, label, calc
        self.text, self.preset, self.tip, self.check = text, preset or {}, tip, check
        hits = [c for c in CALCS if c.title.startswith(calc)]
        if not hits:
            raise RuntimeError("question %s %s: no calculator called %r" % (group, label, calc))
        self.calc = hits[0]


QUESTIONS = []


def Q(group, label, calc, text, preset=None, tip="", check=""):
    QUESTIONS.append(Question(group, label, calc, text.strip("\n"), preset, tip, check))


# ---------------------------------------------------------------- Assignment 1
Q("Assignment 1", "Problem 1", "Compound Interest with Nominal Rate",
  """For a personal investment of _____$ invested in a GIC (Guaranteed Investment Certificate) for _ years at __% interest rate per year (compounded ________), what do you expect to collect (principal plus interest) at the end of the _-th year (first day of the _th year)? Also, identify the Nominal Interest rate per year and the Effective Interest rate per year.
   Nominal Annual Interest Rate = ?
   Effective Annual Interest Rate = ?""",
  {"solve": "F", "P": "100000", "r": "6", "m": "4", "yrs": "5"})

Q("Assignment 1", "Problem 2", "Compare Nominal Rates (EAR)",
  """You are a financial analyst for a mid-sized engineering firm. The company has a surplus of _____$ in its contingency fund and wants to invest it for _ years in a low-risk portfolio. The CFO has narrowed the options down to three different mutual funds, each offering a different nominal return and compounding frequency:
  - Alpha Growth Fund: nominal return of __% per year, compounded ________.
  - Beta Income Fund: nominal return of __% per year, compounded ________ (use a 365-day year).
  - Gamma Bond Fund: nominal return of __% per year, compounded ________.
Part A: For each of the three funds, calculate the Effective Annual Rate (EAR). Show your calculations and round your final EAR values to 3 decimal places (e.g., 8.743%).
Part B: Based on the EARs you calculated, which fund provides the highest effective return?
Part C: Calculate the total value of the _____$ investment after exactly _ years if the company invests in the fund you selected in Part B. Assume that the nominal rate and compounding frequency remain constant over the _ years, and that no additional deposits or withdrawals are made.""",
  {"rs": "8.5, 8.2, 8.7", "ms": "2, 365, 4", "goal": "Highest", "P": "500000", "yrs": "3"},
  tip="Option 1 = Alpha, Option 2 = Beta, Option 3 = Gamma (same order as the lists).")

Q("Assignment 1", "Problem 3", "Compound Interest with Nominal Rate",
  """How much should you invest today at __% interest (compounded ________) to accumulate _____$ in _ years? Perform calculations using the discounting formula.
   Discounting Formula:  P = F / (1+i)^N""",
  {"solve": "P", "F": "1000000", "r": "5.2", "m": "52", "yrs": "30"})

Q("Assignment 1", "Problem 4", "Cash Flow Diagram",
  """Prepare a cash flow diagram based on the following cash flows:
   Time Period (year)    Cash Flow
   t=0                   Receive _____$
   t=1                   Payment of _____$
   t=2                   Payment of _____$
   t=3                   Receive _____$
   t=4                   Receive _____$
   t=5                   Receive _____$
   t=6                   Payment of _____$""",
  {"cf": "1000, -4000, -4000, 5000, 5000, 5000, -6000", "upto": "7"})

# ---------------------------------------------------------------- Assignment 2
Q("Assignment 2", "Problem 1", "Depreciation (SLD and DBD)",
  """(a) Using declining-balance depreciation with d=__%, what is the book value after _ years for an asset costing _____$? What is the depreciation charge in the _th year?
(b) What is the depreciation rate using declining-balance for an asset costing _____$ and having a salvage value of _____$ after _ years?""",
  {"P": "500000", "S": "0", "N": "10", "dsrc": "Given d", "d": "10", "n": "5"},
  tip="Part (a) is set up (d given, year n = 5; 'Charge in the NEXT year' is the 6th-year charge). For part (b) change "
      "'Declining-balance rate d' to 'From salvage value' and type the cost, salvage, life and year n = life.")

Q("Assignment 2", "Problem 2", "DBD Rate that Matches SLD",
  """A machine costs _____$ and has a planned life of _ years, with a salvage value of _____$ (at the end of _ years) using straight-line depreciation. What depreciation rate will result in the same book values, for both the declining-balance and straight-line methods at the end of year _?""",
  {"P": "800000", "S": "200000", "N": "10", "n": "8"})

Q("Assignment 2", "Problem 3", "Compound Interest with Nominal Rate",
  """How much should you invest today (one time deposit) at __% interest (compounded ________) to accumulate _____$ in _ years? Instead of using the discounting formula, first find the factor value (P/F, i, N) = ?
   F = ?        i = ?        N = ?        (P/F, i, N) = ?""",
  {"solve": "P", "F": "250000", "r": "4", "m": "4", "yrs": "15"},
  tip="Press the 'Solve with' button in the top corner to flip between the exact formula and the printed-table factor (P/F, 1%, 60).")

Q("Assignment 2", "Problem 4", "Uneven Cash Flows (any time)",
  """Based on the following cash flow diagram, compute the equivalent net value of these cash flows at n=_ (yr), using i=__% (EAR annually).
   t=0: receive _____$     t=2: receive _____$     t=3: pay _____$     t=5: pay _____$     t=6: receive _____$
   F_ = ?""",
  {"i": "5", "T": "4", "cf": "8000, 0, 20000, -20000, 0, -20000, 25000"})

Q("Assignment 2", "Problem 5", "Net Sum at Time T (varying rates)",
  """Based on the following cash flows with various period interest rates (as shown in the Cash Flow Diagram), find the Net Sum as of period _, i.e., F_ = ?
   Cash flows:  t=0 pay _____$ ;  t=1 receive _____$ ;  t=3 receive _____$ ;  t=7 pay _____$ ;  t=8 receive _____$
   Period rates:  periods 1-3: __% ;  periods 4-5: __% ;  periods 6-8: __%""",
  {"cf": "-20000, 40000, 0, 40000, 0, 0, 0, -20000, 50000", "rates": "3, 3, 3, 5, 5, 7, 7, 7", "T": "5"},
  tip="Rates read off the diagram: 3%, 3%, 3%, then 5%, 5%, then 7%, 7%, 7% (one rate for each of periods 1 to 8).")

# ---------------------------------------------------------------- Assignment 3
Q("Assignment 3", "Problem 1", "Equal Deposits to Reach a Goal",
  """You want _____$ _ years from now for a European trip, and your grandparents give you _____$ today. You plan to make _ additional equal deposits from your part-time job, one deposit at the end of each year. If the bank pays __% interest compounded annually (EAR), how much must your annual deposits be?""",
  {"F": "25000", "P0": "10000", "i": "3", "N": "5"})

Q("Assignment 3", "Problem 2", "Annuity Segments, Value at Time T",
  """A Windsor engineer has developed an app for old photos editing and touchup. PHONTO-Tek, a Canadian software company, has offered her _____$ per year for the first _ years (years 1-_) and then _____$ per year for the following _ years (years _-_) for the rights to use her app. With annual interest rate (EAR) of __%, how much is this offer worth today (t=0)?""",
  {"i": "5", "amts": "50000, 70000", "ss": "1, 6", "es": "5, 10", "Ts": "0"})

Q("Assignment 3", "Problem 3", "Annuity Segments, Value at Time T",
  """Based on Problem 2, if the company PHONTO-Tek has offered an alternative payment plan that will defer its first payment till the end of year _, and pays this engineer _____$ per year for _ years (years _ to _), what is the Present Worth of this alternative payment plan (t=0)? The annual interest rate (EAR) is still __%.""",
  {"i": "5", "amts": "60000", "ss": "6", "es": "20", "Ts": "0"})

Q("Assignment 3", "Problem 4", "Maximum Price to Pay",
  """A new gantry profile laser cutting machine is expected to save ABC-Tool Inc. _____$ per year through reduced labor costs and increased quality. The device will have a life of _ years, and have a salvage value of _____$ at the end of the _th year (salvage value means the used machine can be sold in the open market). If the company can generally expect to get __% return on its capital, how much could it afford to pay for this laser cutting machine (i.e., what is the maximum price for this gantry laser cutting machine that ABC can afford)?""",
  {"A": "50000", "S": "80000", "N": "10", "i": "6"})

Q("Assignment 3", "Problem 5", "Deposits to Fund Later Withdrawals",
  """John and Ella are planning for an education fund for their new born daughter's university expense. They plan to deposit a fixed amount of money ($A dollars) starting at the end of year _ for _ years (t=_ to _ years). After year _, no additional fund will be deposited. The fund will earn __% interest rate annually based on the balance in this education account till it has been emptied. John and Ella figure that they need to make _ equal annual withdrawals in the amount of _____$ at the end of years _, _, _, and _. Find the value for A so the balance will be zero at the end of year _.""",
  {"i": "5", "ds": "1", "de": "10", "W": "30000", "ws": "18", "we": "21"})

# ---------------------------------------------------------------- Assignment 4
Q("Assignment 4", "Problem 1", "Loan Payment & Payoff Time",
  """Beth just bought sets of solar panels to power the ventilation and heating in her _ ft2 greenhouses in Leamington. The panels cost _____$ today and will reduce her electricity bills by average of _____$ per month (average of four seasons). How long will it take her to recoup her investment in the panels if she can earn __% interest, compounded ________, on her money? (Hint: You can use either the Capital Recovery Factor formula or the Series Present Worth Factor formula, or you can use linear interpolation!)""",
  {"P": "24000", "r": "6", "m": "12", "Np": "0", "A": "600"},
  tip="EQUATIONS = exact formula N. TABLES = linear interpolation between the two (P/A, 0.5%, N) table rows, as the hint suggests. "
      "'Planned number of payments' stays 0 here.")

Q("Assignment 4", "Problem 2", "Loan Payment & Payoff Time",
  """Your company has a _____$ loan for a new plasma soldering machine. The interest rate for this loan is __% per year and your company's initial plan is to pay for the loan in exactly _ years. Annual payment is made at the end of each year.
   (a) What is the Annual Payment your company has to pay at the end of each year?
   (b) Based on the initial annual payment calculated above, your company has now decided that it can afford to pay _____$ per year, which is more than the initial annual payment. By paying _____$ annually, how many payments (years) will the loan of _____$ be paid off? Assuming the same interest rate is used, i.e. __% annually.
   (c) By paying _____$ annually, how much is the last payment?""",
  {"P": "800000", "r": "5", "m": "1", "Np": "15", "A": "100000"})

Q("Assignment 4", "Problem 3", "Bond Price",
  """A bond with face value of _____$ pays quarterly interest of __% each quarter. _ interest payments (quarterly) remain before the bond matures. How much would you be willing to pay for this bond today if the next interest payment is due now and you want to earn annually __% but compounded ________ on your money?   Note: Coupon Rate is __% per quarter. Interest rate is __% per quarter. (interest payments starts with period 0 and finish at t=_)""",
  {"face": "5000", "cr": "1.5*4", "m": "4", "yrs": "26/4", "mr": "8", "first": "Now"},
  tip="The coupon is typed per YEAR: 1.5% per quarter -> 1.5*4.  Years to maturity: 26 payments / 4 per year -> 26/4.  "
      "First coupon = 'Now (t=0)'.")

Q("Assignment 4", "Problem 4", "Arithmetic Gradient",
  """For the following cash flows, calculate the Present Worth at an interest rate of __%.
   End of year 1: _____$    year 2: _____$    year 3: _____$    year 4: _____$    year 5: _____$    (a straight-line decrease)""",
  {"i": "10", "N": "5", "A1": "12000", "G": "2000", "dir": "Decreasing", "k": "0", "T": "0", "C0": "0", "div": "1"})

Q("Assignment 4", "Problem 5", "Arithmetic Gradient",
  """A UK lottery prize pays _____$ at the end of the first year, _____$ at the end of the second year, _____$ at the end of the third year, and so on for _ years. If this is the only prize in a lottery, _ tickets are sold, and you could invest your money elsewhere at __% interest rate (compounded annually), how much is each ticket worth, on average?""",
  {"i": "10", "N": "25", "A1": "5000", "G": "1000", "dir": "Increasing", "k": "0", "T": "0", "C0": "0", "div": "100000"},
  tip="'Present worth per share / ticket' is the answer: the prize's present worth divided by the number of tickets.")

# ---------------------------------------------------------------- Assignment 5
Q("Assignment 5", "Problem 1", "Capital Recovery Cost",
  """Amanda is looking at an investment in upgrading an inspection line at her plant. The initial cost would be _____$ with a salvage value of _____$ after _ years. Use the capital recovery formula to determine how much money must be saved every year to justify the investment at __% annual interest rate.""",
  {"P": "500000", "S": "100000", "N": "5", "i": "8", "B": "0"})

Q("Assignment 5", "Problem 2", "Capitalized Cost & Toll Recovery",
  """City of Toronto has built a bypass around the GTA downtown CBD area. The cost of construction of this bypass system costs the city totally _____$ million (present value). In addition, once the bypass starts its operation this year, the annual maintenance cost is estimated to be _____$ per year for many years ahead. If properly maintained, this bypass can be operational indefinitely.
First, calculate the Present Cost (both construction and maintenance cost for many years ahead) using the annual interest rate of __%.
Second, the city wants to recover the cost (construction and maintenance altogether) by collecting tolls. If the tolls collected annually remain to be a constant and the city wishes to recover the cost in exactly _ years (from now till the end of the _ year), how much tolls should be collected each year? Interest rate is still __% annually.""",
  {"C": "100000000", "M": "800000", "i": "5", "N": "15"},
  tip="Type the construction cost in full dollars: $100 million = 100000000.")

Q("Assignment 5", "Problem 3", "Geometric Gradient",
  """Engineers at La Ronde, the largest amusement park in Montreal, are considering an innovation on the existing Monster roller coaster to make it more exciting. The modification has been completed. However, the manager wishes to know the Present Value of the maintenance cost. The maintenance cost for the 1st quarter is _____$ and is expected to grow __% per quarter for the next _ years (totally _ quarters). The manager is using the annual interest rate of __%, compounded ________.
First, find the growth adjusted interest rate i0 = ?
Second, find the Present Value of the next _ years maintenance cost.""",
  {"i": "4/4", "g": "3", "N": "20", "A": "5000", "k": "0", "T": "0"},
  tip="The interest rate per quarter is typed as 4/4 (annual rate / 4). i0 is the first line of the answer.")

Q("Assignment 5", "Problem 4", "Geometric Gradient",
  """Alex is expecting steady growth of __% per year in profits from his new company. All profits are going to be invested and earn at __% interest annually. If profits for this year (at the end of the year) total _____$, how much will be saved at the end of _ years?""",
  {"i": "15", "g": "10", "N": "10", "A": "10000", "k": "0", "T": "10"},
  tip="'Equivalent value at time T' with T = the number of years is the amount saved.")

Q("Assignment 5", "Problem 5", "Account: Deposits, Extras and Fees",
  """Today, Jan. 1, 2026, Kobe starts an investment account and this account guarantees an interest rate of __%, compounded ________. To start, he first transfers his _____$ saving into this account so the account balance is _____$ on Jan. 1, 2026 (t= month 0). In addition, he will continue to add money to this account through two ways for totally _ years.
First, at the end of each month, he will deposit _____$ from his earnings to this account. First _____$ will be deposited on Jan. 31, 2026 (t=1) and last deposit of _____$ will be made on Dec. 31, 2030 (t=_), totally _ monthly deposits (_____$ each).
Second, his grandparents will transfer _____$ to this account once every _ months. First transfer will be made on June 30, 2026 (t=_) and last transfer will be made on Dec. 31, 2030 (t=_), totally _ transfer payments (_____$ each).
In addition, the financial institute which manages this account will charge monthly management fee and this fee will be deducted from the account at the end of each month. The fee for the first month (deducted on Jan. 31, 2026) will be _____$ and this fee is going to increase by _____$ per month thereafter. Therefore, the management fee for the last month of the _-year period (Dec. 31 2030) will be _____$. Find how much will be accumulated at the end of Dec. 31, 2030?""",
  {"r": "6", "m": "12", "N": "60", "P0": "3000", "A": "200", "B": "3000", "k": "6", "F1": "10", "G": "1"})

# ---------------------------------------------------------------- Quiz 1
Q("Quiz 1", "Question 1", "Compound Interest with Nominal Rate",
  """Amanda wants to make a withdrawal of _____$ exactly _ years from today. The bank is offering a GIC (Guaranteed Investment Certificate) with annual interest rate of __%, compounded ________. How much should Amanda deposit today in order to reach her goal?""",
  {"solve": "P", "F": "30000", "r": "5", "m": "12", "yrs": "5"},
  check="Original numbers: $23,376.16  (other choices were 23,505.78 / 24,595.33 / 29,335.22).")

Q("Quiz 1", "Question 2", "Compound Interest with Nominal Rate",
  """Today, Alex deposits _____$ in a GIC which pays annual interest rate of __%, compounded ________. How much does Alex expect to accumulate by the end of _ years?""",
  {"solve": "F", "P": "30000", "r": "6", "m": "365", "yrs": "2"},
  check="Original numbers: $33,824.57  (other choices were 31,987.44 / 32,996.58 / 34,785.61).")

Q("Quiz 1", "Question 3", "Compare Nominal Rates (EAR)",
  """Anne is trying to secure a car loan for the new car she intends to buy after her graduation. The amount she wants to borrow is _____$ CDN. Based on her research about the market, the following 2 financial institutions are to be considered and compared:
  - Sun Bank's car loan program, with nominal annual rate of __%, but compounded ________.
  - Moon Bank's car loan program, with nominal annual rate of __%, but compounded ________.
First, calculate the Effective Annual Rate (EAR) for the Sun Bank.
Second, calculate the Effective Annual Rate (EAR) for the Moon Bank.
Finally, based on the EAR between the Sun Bank and the Moon Bank, which Bank should Anne select in order to minimize the cost of borrowing?""",
  {"rs": "7.25, 7.00", "ms": "2, 365", "goal": "Lowest", "P": "30000", "yrs": "1"},
  tip="Option 1 = Sun Bank, Option 2 = Moon Bank. The 'amount owed after years' line only matters if you also want a balance.",
  check="Original numbers: Sun EAR = 7.3814%, Moon EAR = 7.2501%  ->  select the Moon Bank.")

# ---------------------------------------------------------------- Quiz 2
Q("Quiz 2", "Question 1", "DBD Rate that Matches SLD",
  """Windsor Tool Inc. has purchased a new 300-ton press machine which costs _____$. The accounting department estimates that the life of this machine to be exactly _ years and the salvage value at the end of the _-th year to be _____$.
First, using the Straight-Line Depreciation (SLD) method, what is the book value of this press machine at the end of year _?
Second, if we use the Declining Balance Depreciation (DBD) method, we find that the book value at the end of year _ is the same as using the SLD method. Based on this information, what is the depreciation rate d = ?""",
  {"P": "600000", "S": "100000", "N": "10", "n": "6"},
  check="Original numbers: Book value (SLD, end of year 6) = $300,000;  d = 10.9101%.")

Q("Quiz 2", "Question 2", "Net Sum at Time T (varying rates)",
  """Based on the following Cash Flow Diagram with various period interest rates (as shown in the diagram), find the Net Sum as of Period _, i.e., F_ = ?
   Cash flows:  t=0 pay _____$ ;  t=3 receive _____$ ;  t=7 pay _____$ ;  t=8 receive _____$
   Period rates:  periods 1-3: __% ;  periods 4-6: __% ;  periods 7-8: __%""",
  {"cf": "-3000, 0, 0, 5000, 0, 0, 0, -3000, 6000", "rates": "3, 3, 3, 7, 7, 7, 8, 8", "T": "6"},
  tip="Rates read off the diagram: 3%, 3%, 3%, then 7%, 7%, 7%, then 8%, 8% (periods 1 to 8).",
  check="Original numbers: F6 = $4,475.56  (other choices were 4,203.61 / 4,302.14 / 4,574.47 / 4,633.32).")

# ---------------------------------------------------------------- Quiz 3
Q("Quiz 3", "Question 1", "Annuity Segments, Value at Time T",
  """According to the cash flows given below (also shown in the Cash Flow Diagram), find the Net Sum according to the time periods specified. Interest rate is given as __% per year (period).
   Years 0 to _       No Cash Flow
   Years _ to _       _____$ per year
   Years _ to _       No Cash Flow
   Years _ to _       _____$ per year
   Years _ to _       No Cash Flow
First, find Net Sum at the end of Year _ (i.e., P_ = ?)
Second, find the Net Sum at the end of Year _, (i.e., F_ = ?)""",
  {"i": "5", "amts": "10000, 20000", "ss": "6, 31", "es": "20, 45", "Ts": "2, 55"},
  check="Original numbers: P2 = $142,623.28;  F55 = $1,893,298.30.")

Q("Quiz 3", "Question 2", "Capital Recovery Cost",
  """A new injection molding machine cost ABC-Plastic _____$ today. It can be used for _ years. At the end of the _th year, it can be sold to the open market for _____$. If the annual interest rate is __%, what Net Annual Savings are needed to justify this purchase?""",
  {"P": "600000", "S": "150000", "N": "8", "i": "6", "B": "0"},
  check="Original numbers: Annual savings should be more than $81,468.")

# ---------------------------------------------------------------- Quiz 4
Q("Quiz 4", "Question 1", "Loan Payment & Payoff Time",
  """Your company has received a _____$ loan for the purchase of a new 6-axis CNC machining center. The interest rate for this loan is __% per year. Your company initial plan is to pay off this loan in exactly _ years with _ equal annual payments made at the end of the _ years.
Check the Screen for the complete question and answer the following.
[The on-screen part was not in the files. The answer choices show it asks for:]
   - Annual Payment (_ equal payments) = ?
   - Payback in how many years  (paying _____$ per year)?
   - Last Payment (when paying _____$ in the earlier years) = ?""",
  {"P": "700000", "r": "9", "m": "1", "Np": "15", "A": "100000"},
  tip="The $100,000 per year is taken from the wording of the answer choices ('Last Payment when pay $100,000 earlier years'). "
      "If the on-screen question uses another payment, type it into 'Payment you actually make'.",
  check="Original numbers: Annual payment = $86,842;  payback in 12 years;  last payment = $54,791.44.")

Q("Quiz 4", "Question 2", "Bond Price",
  """A bond with a face value of _____$ pays a coupon rate of __% per quarter. This bond will mature in _ years (_ quarters) and the first interest payment is exactly one quarter from now. The annual interest rate is __%, compounded ________. With those information, find the Present Worth (PW) of this bond.""",
  {"face": "10000", "cr": "1.0*4", "m": "4", "yrs": "25", "mr": "8", "first": "End"},
  tip="The coupon is typed per YEAR: 1% per quarter -> 1.0*4. First coupon = 'End of period 1'.",
  check="Original numbers: PW = $5,690.10  (other choices were 7,845.00 / 12,581.30 / 13,151.45 / 16,302.90).")

# ---------------------------------------------------------------- Quiz 5
Q("Quiz 5", "Question 1", "Capital Recovery Cost",
  """A new injection molding machine cost ABC-Plastic _____$ today. It can be used for _ years. At the end of the _th year, it can be sold to the open market for _____$. If the annual interest rate is __%, what Net Annual Savings are needed to justify this purchase?""",
  {"P": "800000", "S": "150000", "N": "8", "i": "9", "B": "0"},
  check="Original numbers: Annual savings should be more than $130,935.5.")

Q("Quiz 5", "Question 2", "Quarterly Gradient",
  """Amanda has opened an investment account for her family that guarantees annual interest rate __%, compounded ________.
She plans to deposit _____$ a quarter from today (end of the 1st quarter). Subsequent quarterly deposits will increase by _____$ per quarter for a total of _ years (_ quarterly deposits as an arithmetic gradient series with G=_____$). The last deposit at the end of year _ (end of quarter _) will be _____$ + (_____ x _).
Amanda will stop adding fund to this account after _ years and she will start the 1st annual withdrawal at the end of Year _ in the amount of X dollars.
She will empty the account by making _ annual withdrawals at the end of year _, _, etc. Last annual withdrawal will be made at the end of year _. These _ annual withdrawals will increase by __% annually, i.e., X for year _, X(1+__%) for year _, X(1+__%)^2 for year _, ... and X(1+__%)^_ for year _.
First, find out how much has been accumulated at the end of Year _ (right after the _th quarterly deposit).
Second, find the value for X, the amount of the first annual withdrawal at the end of year _.""",
  {"r": "6", "m": "4", "A1": "12000", "G": "600", "Nq": "60", "g": "2", "Nw": "15"},
  tip="Quarterly deposits are an arithmetic gradient (A' = first deposit, G = increase); the withdrawals are a geometric gradient "
      "that starts at X one year after the last deposit.",
  check="Original numbers (answer key): accumulated 2,603,173.8;  X = 239,739.2.  Press 'Solve with: TABLES' to reproduce the key "
        "(2,603,173.80 and 239,738.49); exact equations give 2,603,161.89 and 239,737.40.")


# =====================================================================
#  Final-exam additions
# =====================================================================

# Results and input descriptors shared by the desktop and terminal interfaces.
LET=string.ascii_uppercase

def fmt(x):
    if isinstance(x,str): return x
    if x is None: return 'undefined'
    if abs(x)>1e13 or 0<abs(x)<0.0001: return f'{x:.8g}'
    digits=4 if abs(x)>=100 else 6 if abs(x)>=.01 else 8
    return f'{x:,.{digits}f}'.rstrip('0').rstrip('.') if x else '0'

@dataclass
class Result:
    name: str
    x: object
    unit: str=''
    table: object=None
    table_label: str='table'
    visible: str=''
    def display(self,val):
        one=lambda a: fmt(a)+(self.unit if self.unit!='ratio' and a is not None else '')
        if isinstance(val,list): return '  /  '.join(map(one,val)) or 'none'
        return one(val)

class Report:
    def __init__(self):
        self.results=[]
        self.notes=[]
        self.headers=[]
        self.rows=[]
        self.diagram=None
        self.extra=[]
    def add(self,name,x,unit='',alt=None,tag='table'):
        self.results.append(Result(name,x,unit,alt,tag))
    def rate(self,name,x,alt=None,tag='interpolation'):
        self.add(name,None if x is None else 100*x,'%',None if alt is None else 100*alt,tag)
    def note(self,s):
        self.notes.append(s)
    def tab(self,heads,rows):
        self.headers=heads
        self.rows=rows

def fld(k,label,example='',kind='num',hint='',optional=False):
    f=Field(k,label,str(example),kind,hint=hint)
    f.optional=optional
    return f

def pick(k,label,*items):
    return Field(k,label,kind='choice',opts=items)

def percent(k,label,d,optional=False): return fld(k,label+' (%)',d,'pct',optional=optional)
def marr(d=8,optional=False): return percent('i','MARR per period',d,optional)
def lst(k,label,d='',hint='',optional=False): return fld(k,label,d,'list',hint,optional)
def raw(k,label,d='',hint='',optional=False): return fld(k,label,d,'raw',hint,optional)

TOPICS=[]
def topic(code,name,desc,fields,keys='',example='',target=''):
    def wrap(fn):
        c=Calc(code,name,desc,fields,fn,kw=keys)
        c.guided=True
        c.options=example
        c.target=target
        TOPICS.append(c)
        return fn
    return wrap

def divide(x,y): return x/y if y and x is not None else None

def ratio_report(ca,la,cl,ll,inv=None,pre=None,sales=None,net=None):
    r=Report()
    assets=ca+la
    debt=cl+ll
    eq=assets-debt
    r.add('Current ratio',divide(ca,cl),'ratio')
    r.add('Equity ratio',divide(eq,assets),'ratio')
    if inv is not None:
        quick=ca-inv-(pre or 0)
        r.add('Quick / acid-test ratio',divide(quick,cl),'ratio')
        if sales is not None: r.add('Inventory turnover',divide(sales,inv))
        r.add('Quick assets',quick)
        if pre is None: r.note('Prepaids assumed zero.')
    if net is not None:
        r.add('Return on assets',divide(net,assets),'ratio')
        r.add('Return on equity',divide(net,eq),'ratio')
    r.add('Total assets',assets)
    r.add('Total liabilities',debt)
    r.add('Owners’ equity',eq)
    r.add('Net working capital',ca-cl)
    r.note('Current = CA / CL. Equity = assets − liabilities. Equity ratio = equity / assets.')
    r.note('Quick = (CA − inventory − prepaids) / CL. Turnover = sales / inventory. ROA and ROE use net income after tax.')
    if inv is None and (sales is not None or pre is not None): r.note('Enter inventory to use prepaids or sales.')
    return r

@topic('Q1','Financial ratios','Enter the four balance-sheet sections in order. Use one unit for all amounts.',
       [lst('a','Current assets   ·   long-term assets','500 3500'),lst('b','Current liabilities   ·   long-term liabilities','500 1500'),
        fld('inv','Inventory','','num',optional=True),fld('pre','Prepaids','','num',optional=True),
        fld('s','Sales','','num',optional=True),fld('net','Net income after tax','','num',optional=True)],
       'current equity quick acid test inventory turnover roa roe balance sheet tutorial 9','1 1.2 1.5 2 | .25 .4 .5 .6')
def ratios(v):
    require(len(v['a'])==len(v['b'])==2,'Use two numbers for each side, e.g. 500 3500 and 500 1500.')
    return ratio_report(*v['a'],*v['b'],v['inv'],v['pre'],v['s'],v['net'])

def flow_field(d): return lst('cf','Signed cash flows starting at t = 0',d,'Keep every zero.   −100 30x4   means −100 30 30 30 30.')
def check_cf(cf):
    require(len(cf)>1 and any(cf),'Enter t = 0 and later flows. An all-zero stream has no unique rate.')

@topic('Q2','IRR • all roots','Use receipts as positive and payments as negative. Enter all rate options in one group.',
       [flow_field('30 30 -110 -110 40 130'),pick('scope','Which roots?','Positive only','All above −100%','Include zero and positive'),marr('',True)],
       'non simple multiple internal rate of return polynomial positive roots sign changes','3.022 4.206 5.250 6.950 34.118 51.680 66.850 93.426')
def irr_report(v):
    cf=v['cf']
    check_cf(cf)
    roots=all_rates(cf)
    k=changes(cf)
    use=[x for x in roots if v['scope'].startswith('All') or x>0 or x==0 and v['scope'].startswith('Include')]
    r=Report()
    r.add('IRR • '+v['scope'].lower(),[100*x for x in use],'%')
    r.add('Sign changes',k)
    r.note(('Simple' if k==1 else 'Non-simple' if k>1 else 'No sign change')+' after skipping zeros. All distinct IRRs above −100%: '+rates_text(roots)+'.')
    if k>1: r.note('More than one sign change can give several IRRs. For the decision use PW at MARR or the ERR tool.')
    r.note('Solve Σ CF(t) · (1 + i)^(N − t) = 0. A repeated root is reported once.')
    if v['i'] is not None: r.add('PW at MARR',pw(cf,v['i']))
    r.diagram=CFDiagram(cf)
    return r

def pw(cf,i):
    return math.fsum(x/(1+i)**j for j,x in enumerate(cf))

def tabval(fn):
    old=TBL[0],MISS[0]
    try:
        TBL[0],MISS[0]=True,False
        x=fn()
        return None if MISS[0] else x
    finally: TBL[0],MISS[0]=old

def cost_life(xs):
    require(len(xs) in (3,4),'Each machine needs price, life, annual cost and optionally salvage.')
    p,n,a=xs[:3]
    require(p>=0,'Use a positive purchase cost.')
    return p,whole(n,1000),a,xs[3] if len(xs)==4 else 0

def study_before_last(data,h,i):
    p,n,a,s=data
    return p+a*PA(i,h)+(p-s)*sum(PF(i,k) for k in range(n,h,n))

@topic('Q3','Unequal lives & salvage','For two cost alternatives. The LCM repeats both lives. Study-period salvage is a separate calculation.',
       [marr(7),lst('a','A   ·   price   life   annual cost   [salvage]','135 5 2','Combine expenses with +, e.g. 3700 8 200+150.'),
        lst('b','B   ·   price   life   annual cost   [salvage]','190 11 3.5'),fld('h','Study length (blank = life of A)',5,optional=True),
        fld('sa','A resale at study end if partway through life','',optional=True),fld('sb','B resale at study end, if given','',optional=True)],
       'lcm annual worth present worth study period equivalent breakeven salvage machines EAC tutorial 7',
       '409.195 429.132 471.484 486.857 | 27.168 28.838 30.043 33.004 | 81.235 85.766 89.667 97.939')
def lives(v):
    i=v['i']
    a,b=cost_life(v['a']),cost_life(v['b'])
    h=whole(v['h'] if v['h'] is not None else a[1],10000)
    L=math.lcm(a[1],b[1])
    sa=v['sa'] if v['sa'] is not None else (a[3] if h%a[1]==0 else None)
    def aw(d):
        p,n,c,s=d
        return p*AP(i,n)+c-s*AF(i,n)
    def lcmp(d): return aw(d)*PA(i,L)
    def short_a(): return study_before_last(a,h,i)-sa*PF(i,h)
    def short_b(): return study_before_last(b,h,i)
    def target(): return (short_b()-short_a())/PF(i,h)
    r=Report()
    def calc(name,fn): r.add(name,fn(),alt=tabval(fn))
    calc('PW cost A over LCM',lambda:lcmp(a))
    calc('Annual cost B',lambda:aw(b))
    if sa is not None:
        calc(f'B resale to tie at t = {h}',target)
        r.note(f'B costs less over {h} periods if its resale exceeds {fmt(target())}.')
    else: r.note('Enter A resale at the study date to solve for B resale. A is partway through a life.')
    calc('Annual cost A',lambda:aw(a))
    calc('PW cost B over LCM',lambda:lcmp(b))
    r.add('LCM',L)
    r.add('Lower repeated cost',winner(aw(a),aw(b)))
    if sa is not None:
        calc('Study PW cost A',short_a)
        calc('Study PW B before final resale',short_b)
        sb=v['sb'] if v['sb'] is not None else (b[3] if h%b[1]==0 else None)
        if sb is not None:
            cost=short_b()-sb*PF(i,h)
            r.add('Study PW cost B',cost)
            r.add('Lower study cost',winner(short_a(),cost))
    r.note('AW cost = P(A/P) + annual cost − S(A/F). Repeated PW = AW × (P/A,i,LCM).')
    r.note('Resale to tie = (PW of B before final resale − PW of A) × (1+i)^study length. Earlier replacements include net trade-in.')
    return r

def winner(x,y):
    return 'Tie' if math.isclose(x,y,abs_tol=1e-10) else ('A' if x<y else 'B')

def payback(cf,i=0):
    bal=cf[0]
    if bal>=0: return 0.
    for j,f in enumerate(cf[1:],1):
        net=f/(1+i)**j
        if net>0 and (net>=-bal or math.isclose(net,-bal,rel_tol=1e-12)):
            return min(j,j-1-bal/net)
        bal+=net
    return None

def order(vals,reverse=False):
    seq=sorted(range(len(vals)),key=lambda j:vals[j],reverse=reverse)
    parts=[]
    for k,j in enumerate(seq):
        if k and math.isclose(vals[j],vals[seq[k-1]],abs_tol=1e-9): parts.append('=')
        parts.append(LET[j])
    return ''.join(parts)

@topic('Q4','Rank PW & payback','One signed timeline per project, separated by |. Start each at t = 0. Enter rankings like ABC ACB BAC BCA CAB CBA.',
       [marr(),raw('projects','A | B | C | …    in the original order','-2200 600x20 | -1500 400x10 700x10 | -2500 500x20~20',
       '500x20~20 = 20 payments starting at 500, up 20 each time.'),
        pick('timing','Payback timing','Throughout year','End of year')],
       'gradient uniform two blocks cash flows order ranking short long tutorial 6',
       'ABC ACB BAC BCA CAB CBA | ABC ACB BAC BCA CAB CBA')
def rank(v):
    sets=[series(x) for x in v['projects'].split('|')]
    require(2<=len(sets)<=12 and all(len(x)>1 for x in sets),'Use 2–12 complete timelines, separated by |.')
    require(len(set(map(len,sets)))==1,'Use equal horizons. For different lives use the unequal lives tool or extend each timeline.')
    r=Report()
    p=[pw(x,v['i']) for x in sets]
    b=[payback(x) for x in sets]
    if v['timing'].startswith('End'): b=[math.ceil(x-1e-10) if x is not None else None for x in b]
    r.add('PW • high to low',order(p,True))
    r.add('Payback • short to long',order([math.inf if x is None else x for x in b]))
    r.note('Read CAB as C, then A, then B. Equal signs mark ties. Unrecovered projects sort last.')
    for j,x in enumerate(sets):
        r.add('PW '+LET[j],p[j])
        r.add('Payback '+LET[j],b[j])
        r.add('AW '+LET[j],p[j]*AP(v['i'],len(x)-1))
    r.note('PW includes t = 0. Simple payback uses undiscounted flows. Within a year use unrecovered cost / that year’s receipt.')
    r.tab(['t']+list(LET[:len(sets)]),[[j,*row] for j,row in enumerate(zip(*sets))])
    return r

@topic('Q5','Infinite life & rework','Enter one or more projects. Each row starts with first cost and annual cost. Add any periodic cost and its interval.',
       [marr(6),raw('projects','First   annual   rework   interval   |   next project','5000000 200000 2000000 10 | 8000000 50000 2500000 30','More cycles on one project? Append cost and interval pairs.')],
       'capitalized costs forever perpetual runway asphalt periodic perpetuity',
       '10862333 9225750 8005455 7618333 7373692 | 8050192 8502917 8668636 9000938 9360417')
def infinite(v):
    i=v['i']
    require(i>0,'Perpetual costs need a positive rate.')
    r=Report()
    sums=[]
    for j,t in enumerate(v['projects'].split('|')):
        xs=series(t)
        require(j<12 and len(xs)>=2 and len(xs)%2==0,'Enter first and annual cost, then pairs of rework cost and interval.')
        cycles=[(c,whole(n,10000)) for c,n in zip(xs[2::2],xs[3::2])]
        def total(): return xs[0]+xs[1]/i+sum(c*AF(i,n)/i for c,n in cycles)
        sums.append(total())
        r.add('Infinite PW cost '+LET[j],total(),alt=tabval(total))
    if len(sums)>1: r.add('Cost order • low to high',order(sums))
    for j,z in enumerate(sums): r.add('Annual cost '+LET[j],z*i)
    r.note('PW = first + annual/i + Σ rework × (A/F,i,interval)/i. First rework occurs at the end of its interval.')
    return r

def ann_rates(p,a,n,s=0):
    return all_rates([-p]+[a]*(n-1)+[a+s])

def interp(p,a,n,s=0):
    points=[(0.,-p+n*a+s)]
    for rate in PRINT_RATES:
        i=rate/100
        if not table_ok(i,n): continue
        z=tabval(lambda:-p+a*PA(i,n)+s*PF(i,n))
        u,y=points[-1]
        if z*y<=0 and y!=z: return u+(i-u)*y/(y-z), (u,y,i,z)
        points.append((i,z))
    return None,None

def uniform(r,p,a,n,s=0,label='IRR'):
    roots=ann_rates(p,a,n,s)
    if len(roots)==1:
        approx,bounds=interp(p,a,n,s)
        r.rate(label,roots[0],approx)
        if bounds:
            l,x,h,y=bounds
            r.note(f'{label} table bracket: PW({pc(l,2)}) = {fmt(x)}, PW({pc(h,2)}) = {fmt(y)}. Linear estimate {pc(approx,5)}.')
    else:
        r.add(label,[x*100 for x in roots],'%')
    return roots

@topic('Q6','Known PW → revenue & IRR','Use the signed net PW at MARR and a positive first cost. Uniform receipts start at t = 1.',
       [fld('w','Known net PW',166224),fld('p','First cost',600000),fld('n','Life',20),marr(10),fld('s','End salvage (blank = 0)','',optional=True)],
       'lost missing information uniform annual revenue known present worth irr tutorial 8','50000 60000 70000 80000 90000 | 13.887 15.027 15.777 16.703 19.426')
def lost(v):
    p,w,n,i,s=v['p'],v['w'],whole(v['n'],2000),v['i'],v['s'] or 0
    require(p>0,'Enter the first cost as a positive amount.')
    def annual(): return (w+p-s*PF(i,n))/PA(i,n)
    a=annual()
    r=Report()
    r.add('Annual net revenue',a,alt=tabval(annual))
    uniform(r,p,a,n,s)
    r.note('A = (PW + P − S × P/F) / (P/A). Then solve −P + A(P/A,IRR,N) + S(P/F,IRR,N) = 0.')
    return r

@topic('Q7','Precise & approximate ERR','Use net cash flow in each period, including zero years. Both methods follow Module 5.',
       [flow_field('15000 -65000 0 50000'),marr(11)],
       'external rate return non simple project balance exact multiple err tutorial 8',
       '1.6920 1.9501 2.4090 2.8188 | 4.1556 4.9679 5.1860 5.4099')
def err_report(v):
    cf,i=v['cf'],v['i']
    check_cf(cf)
    require(min(cf)<0<max(cf),'ERR needs both positive and negative flows.')
    e,a=err_rates(cf,i)
    r=Report()
    r.rate('Precise ERR',e)
    r.rate('Approximate ERR',a)
    r.add('PW at MARR',pw(cf,i))
    r.add('Sign changes',changes(cf))
    if len(cf)<=181: r.add('IRR • all',[x*100 for x in all_rates(cf)],'%')
    r.note('Precise ERR makes the last balance zero. Positive balances grow at MARR and negative ones at precise ERR.')
    r.note('Approximate ERR moves each receipt to the end at MARR and each payment at approximate ERR. Their final values must cancel.')
    if e is None or a is None: r.note('Undefined means no isolated solution above −100% under that convention.')
    if e is not None:
        rows=[[0,cf[0],'—',cf[0]]]
        b=cf[0]
        for j,f in enumerate(cf[1:],1):
            k=i if b>=0 else e
            b=b*(1+k)+f
            rows.append([j,f,pc(k),0 if abs(b)<1e-8 else b])
        r.tab(['t','Flow','Rate used','Closing balance'],rows)
    return r

def matrix_rows(text):
    return [[None if x in ('?','-','_') else scalar(x)/100 for x in tokens(row)] for row in text.split('|')] if text else []

def run_matrix(r,i,rows,force=False):
    require(1<=len(rows)<=20,'Enter up to 20 rows, sorted by increasing first cost.')
    best=-1
    trace=[]
    for j,row in enumerate(rows):
        require(len(row)==j+1,'Row '+LET[j]+' needs '+str(j+1)+' cells starting with its own IRR. Use ? for an unused cell.')
        if j==0 and force:
            best=0
            trace.append(['Required service','A','—','A'])
            continue
        test=row[best+1]
        name=LET[best] if best>=0 else 'Do nothing'
        require(test is not None,'Missing comparison for '+name+' → '+LET[j]+'. Fill in that table cell.')
        if test>=i-1e-12: best=j
        trace.append([name,LET[j],pc(test,5),LET[best] if best>=0 else 'Do nothing'])
    r.add('Selected project',LET[best] if best>=0 else 'NONE')
    r.tab(['Defender','Challenger','Test IRR','Winner'],trace)
    r.note('Compare each higher-cost challenger with the current winner. Use overall IRR only against do-nothing. A tie at MARR moves to the challenger here (economic indifference).')

@topic('Q8','Incremental IRR • A & B','Enter the first two projects, then optional rows C onward. Projects must already be in increasing cost order.',
       [marr(8),fld('n','Common life',20),lst('a','A   ·   cost   annual net benefit   [salvage]','936496 110000'),
        lst('b','B   ·   cost   annual net benefit   [salvage]','1165896 130000'),
        raw('rows','Remaining rows C | D | E | …   (%)','11 7 8.5 | 10 11 7.5 7 | 10 7 9 7.5 6 | 12 10.5 8.5 6.5 9 8.5',
            'C overall, A→C, B→C | D overall, A→D, B→D, C→D | …   Use ? for unused cells.',True)],
       'matrix challenge mutually exclusive increment winner table tutorial 8','7 8 9 10 | 6 7 8 9 | C D E F')
def incremental(v):
    n=whole(v['n'],2000)
    def parts(d):
        require(len(d) in (2,3),'Enter cost, net annual benefit and optionally salvage.')
        return d if len(d)==3 else [*d,0.]
    a,b=parts(v['a']),parts(v['b'])
    require(0<a[0]<b[0],'Put the lower positive cost first.')
    delta=[y-x for x,y in zip(a,b)]
    r=Report()
    def calc(data,label,show=True):
        p,y,s=data
        roots=uniform(r,p,y,n,s,label) if show else ann_rates(p,y,n,s)
        return roots[0] if len(roots)==1 and y>=0 and y+s>=0 else None
    ar=calc(a,'IRR of A')
    dr=calc(delta,'Incremental IRR • A → B')
    br=calc(b,'IRR of B',False)
    if ar is not None and (dr if ar>=v['i']-1e-12 else br) is not None:
        run_matrix(r,v['i'],[[ar],[br,dr]]+matrix_rows(v['rows']))
    else:
        r.note('No conventional unique IRR for a required comparison. Compare PW instead.')
    r.rate('IRR of B',br)
    r.add('Extra first cost',delta[0])
    r.add('Extra annual benefit',delta[1])
    r.note('Increment = B − A, including the difference in salvage. If A fails, test B against do-nothing. Calculated rates use full precision.')
    return r

@topic('Rates','IRR matrix • given rates','Use this if all needed rates are already in a triangular table. Sort by first cost.',
       [marr(10),raw('rows','A | B | C | D | …    (%)','9 | 11 ? | 11 9 11 | 13 11 15 9 | 19 16 16 8 9 | 15 10.5 14 13 6 9.5','Overall first, then increments versus A, B, …   Mark unused cells with ?.'),
        pick('base','Starting alternative','Do nothing','A is required')],'mutually exclusive challenger overall increment tutorial 8','A B C D E F')
def matrix(v):
    r=Report()
    run_matrix(r,v['i'],matrix_rows(v['rows']),v['base'].startswith('A'))
    return r

@topic('Rates','Uniform project & IRR','Enter a positive first cost. Use a negative annual amount for expenses. All amounts use the same period.',
       [fld('p','First cost',36000),fld('a','Net benefit per period',3200),fld('n','Periods',20),marr(),fld('s','Final salvage (blank = 0)','',optional=True)],
       'simple interpolation return pw aw fw annual equivalent worth payback net savings windows tutorial 7')
def level(v):
    p,a,n,i,s=v['p'],v['a'],whole(v['n'],2000),v['i'],v['s'] or 0
    require(p>=0,'Use a positive cost.')
    r=Report()
    uniform(r,p,a,n,s)
    def net(): return -p+a*PA(i,n)+s*PF(i,n)
    def annual(): return -p*AP(i,n)+a+s*AF(i,n)
    r.add('Present worth',net(),alt=tabval(net))
    r.add('Annual worth',annual(),alt=tabval(annual))
    r.add('Future worth',net()*FP(i,n))
    r.add('Simple payback without salvage',p/a if a>0 and p<=n*a else None)
    r.note('PW = −P + A(P/A) + S(P/F). Linear interpolation uses the adjacent available rates in the course tables.')
    return r

@topic('Rates','Interpolate between trials','Use two bracketing trials. To solve for IRR, enter net PW at each trial rate and set the target to zero.',
       [lst('x','Low and high x (e.g. rates in %)', '6 7'),lst('y','Corresponding values or factors','11.47 10.594'),fld('goal','Target y','11.25')],
       'linear table factor bracket trial and error')
def interpolation(v):
    require(len(v['x'])==len(v['y'])==2,'Use two values in each list.')
    a,b=v['x']
    x,y=v['y']
    g=v['goal']
    require(y!=x and a!=b and min(x,y)<=g<=max(x,y),'Choose distinct points that bracket the target.')
    r=Report()
    r.add('Interpolated x',a+(b-a)*(g-x)/(y-x))
    r.note('x = x₁ + (x₂ − x₁)(target − y₁)/(y₂ − y₁). Rate inputs in percent give percent output.')
    return r

@topic('Compare','Payback • simple & discounted','Enter a positive purchase price and net receipts from t = 1. Include zero years. For level flows use 13000x10.',
       [fld('p','First cost',30000),lst('flows','Net receipts starting in year 1','13000x10','Use arithmetic, e.g. (5000+5500+4000-1000-500)x10.'),marr(8,True)],
       'nonuniform full year interpolation recovery payback period')
def repayment(v):
    require(v['p']>0 and v['flows'],'Enter a positive price and subsequent net receipts.')
    cf=[-v['p']]+v['flows']
    i=v['i']
    r=Report()
    for label,k in [('Simple',0),('Discounted',i)]:
        if k is None: continue
        x=payback(cf,k)
        r.add(label+' • throughout year',x)
        r.add(label+' • end of year',math.ceil(x-1e-10) if x is not None else None)
    r.note('Undefined = unrecovered in the entered horizon. Fractional payback interpolates the recovery year. End-of-year payback rounds up.')
    bal=d=0
    rows=[]
    for t,x in enumerate(cf):
        bal+=x
        d+=x/(1+(i or 0))**t
        rows.append([t,x,bal,d if i is not None else '—'])
    r.tab(['t','Flow','Cumulative','Discounted total'],rows)
    return r

@topic('Compare','Growing costs & savings','Use for a level annual benefit with arithmetic or geometric operating costs.',
       [marr(7),lst('data','Price   life   annual savings   salvage','275000 15 60000 20000'),
        fld('a','Year 1 expense',5000),pick('mode','Expense growth','Geometric (%)','Arithmetic (amount)'),
        fld('g','Growth per year',10)],'maintenance net annual worth gradient cost tutorial 6')
def growing(v):
    p,n,b,s=cost_life(v['data'])
    a,g,i=v['a'],v['g'],v['i']
    geo=v['mode'].startswith('Geo')
    require(not geo or g>-100,'Use growth greater than −100%.')
    def exp(): return a*PAg(i,g/100,n)*AP(i,n) if geo else a+g*AG(i,n)
    def aw(): return b-p*AP(i,n)+s*AF(i,n)-exp()
    r=Report()
    r.add('Annual net worth',aw(),alt=tabval(aw))
    r.add('Net PW',aw()*PA(i,n))
    r.add('Annualized expense',exp())
    r.note('AW = savings − P(A/P) + S(A/F) − equivalent annual expense.')
    return r

@topic('Compare','Weighted cost of capital','Enter capital and corresponding rates in the same order. Enter effective costs after any required tax adjustment.',
       [lst('cap','Capital amounts or relative weights','100000 327000'),fld('rates','Costs of capital in order (%)','10 16.5','plist','For a mean equity rate use (18000+54000+90000)/3/327000*100.')],
       'wacc marr debt equity expected returns')
def capital(v):
    w,y=v['cap'],v['rates']
    require(w and len(w)==len(y) and min(w)>=0 and sum(w)>0,'Use equal length lists with nonnegative weights and a positive total.')
    r=Report()
    r.rate('WACC',sum(x*z for x,z in zip(w,y))/sum(w))
    r.add('Total capital or weight',sum(w))
    r.tab(['Capital','Weight','Rate','Contribution'],[[x,pc(x/sum(w)),pc(z),pc(z*x/sum(w))] for x,z in zip(w,y)])
    r.note('WACC = Σ capital × rate / total capital. For the lecture’s simplified example use debt and equity rates directly.')
    return r

@topic('Accounts','Balance sheet • missing item','Use one ? for the missing subtotal. Combine components with + and subtract accumulated depreciation.',
       [raw('items','Current assets   long assets   current debt   long debt   equity','54200 34500 22100 ? 53550','Exactly five entries. Use 0 for a known zero.'),
        fld('known','Other known amounts in the missing section','',optional=True)],'owners liabilities long term debt plug net worth accounting book value')
def balance(v):
    a=tokens(v['items'])
    require(len(a)==5 and a.count('?')==1,'Use five entries with one ? in place of the unknown.')
    idx=a.index('?')
    names=['Current assets','Long-term assets','Current liabilities','Long-term liabilities','Equity']
    x=[scalar(t) if t!='?' else 0 for t in a]
    x[idx]=(sum(x[2:])-sum(x[:2]))*(1 if idx<2 else -1)
    r=Report()
    r.add(names[idx],x[idx])
    if v['known'] is not None: r.add('Missing line within that section',x[idx]-v['known'])
    r.add('Total assets',sum(x[:2]))
    r.add('Total liabilities',sum(x[2:4]))
    r.add('Working capital',x[0]-x[2])
    r.note('Current + long-term assets = current + long-term liabilities + equity. Enter land without depreciation.')
    return r

@topic('Accounts','Income statement','Use positive expense amounts. Include selling, operating, depreciation, interest and other expenses once each.',
       [fld('sales','Net sales',680000),fld('cogs','Cost of goods sold',310000),lst('ex','Expenses excluding tax and COGS','14000 72000 18000'),
        pick('taxmode','Income tax given as','Rate (%)','Amount'),fld('tax','Tax rate or amount',26.5),
        fld('div','Dividends (blank = 0)','',optional=True),fld('re','Opening retained earnings','',optional=True)],
       'gross profit income tax net after sales expense dividends retained earnings')
def income(v):
    s=v['sales']
    gross=s-v['cogs']
    e=sum(v['ex'])
    pretax=gross-e
    tax=pretax*v['tax']/100 if v['taxmode'].startswith('Rate') else v['tax']
    net=pretax-tax
    r=Report()
    for label,x in [('Gross profit',gross),('Total expenses',e),('Income before taxes',pretax),('Income tax',tax),('Net income after taxes',net),('Increase in retained earnings',net-(v['div'] or 0))]: r.add(label,x)
    if v['re'] is not None: r.add('Closing retained earnings',v['re']+net-(v['div'] or 0))
    r.add('Net margin',divide(net,s),'ratio')
    r.note('Gross profit = sales − COGS. Deduct expenses, then tax, then dividends for the change in retained earnings. Rate mode uses signed pretax income.')
    return r

@topic('Accounts','Horizontal & vertical analysis','For one line or a full list of corresponding statement items. Vertical bases are sales or total assets.',
       [lst('old','Earlier amounts','500000 240000 99000 103635'),lst('new','Later amounts','680000 370000 104000 195510'),
        lst('base','Earlier and later bases','500000 680000',optional=True)],
       'percentage change common size dollar analysis growth overrun budget')
def analysis(v):
    a,b,base=v['old'],v['new'],v['base']
    require(0<len(a)==len(b)<=100 and len(base) in (0,2),'Enter matching lists and either two bases or none.')
    r=Report()
    rows=[]
    for j,(x,y) in enumerate(zip(a,b),1):
        d=y-x
        r.add(f'Line {j} • change',d)
        r.rate(f'Line {j} • change %',divide(d,x))
        if base:
            r.rate(f'Line {j} • old share',divide(x,base[0]))
            r.rate(f'Line {j} • new share',divide(y,base[1]))
        rows.append([j,x,y,d,pc(d/x) if x else 'undefined'])
    r.tab(['Line','Old','New','Change','Change %'],rows)
    r.note('Horizontal = (new − old)/old. Vertical = item / same-period base. A zero denominator is undefined.')
    return r

@topic('Replace','Economic life & replacement','Use today’s market value for an existing asset. Installation is a one-time cost for the new machine only.',
       [marr(5),lst('a','A   ·   current price   installation   depreciation %','60000 0 40','For a used asset, enter its value today and 0 installation.'),
        raw('om','A   ·   O&M starting in year 1','0 5000 10000 15000 18000 20000 25000 30000 35000 40000','List, 300x15~300 for a gradient, or 50000x9@10 for 10% growth.'),
        lst('sa','A   ·   explicit resale values, years 1 onward','',optional=True),
        lst('b','B   ·   price   installation   depreciation %','',optional=True),raw('omb','B   ·   O&M from year 1','',optional=True),
        lst('sb','B   ·   explicit resale values','',optional=True)],
       'EAC EUAC O&M replacement challenger defender minimum 7.1 7.2 annualized maintenance')
def replace(v):
    i=v['i']
    r=Report()
    rows=[]
    mins=[]
    require(bool(v['b'])==bool(v['omb']) and (v['b'] or not v['sb']),'For B, fill both price data and O&M.')
    for label,k,om,s in [('A','a','om','sa'),('B','b','omb','sb')]:
        if not v[k]: continue
        require(len(v[k])==3,'Enter price, installation and depreciation in percent. With explicit resale, use 0 for depreciation.')
        p,install,d=v[k]
        require(p>=0 and 0<=d<=100,'Check price and depreciation (0 to 100).')
        m=re.fullmatch(r'(.+?)x(\d+)@(.+)',v[om])
        if m:
            base,g=scalar(m[1]),scalar(m[3])/100
            expenses=[base*(1+g)**j for j in range(whole(int(m[2])))]
        else: expenses=series(v[om])
        require(1<=len(expenses)<=600 and (not v[s] or len(expenses)==len(v[s])),'Supply one O&M cost and, if used, one resale per year (up to 600).')
        def schedule():
            out=[]
            cum=0.
            for j,expense in enumerate(expenses,1):
                sal=v[s][j-1] if v[s] else p*(1-d/100)**j
                cap=(p+install-sal)*AP(i,j)+sal*i
                cum+=expense*PF(i,j)
                op=cum*AP(i,j)
                out.append([label,j,sal,cap,op,cap+op])
            return out
        work=schedule()
        rows+=work
        best=min(work,key=lambda row:row[-1])
        mins.append(best[-1])
        alt=tabval(lambda:min(schedule(),key=lambda row:row[-1]))
        r.add('Economic life '+label,best[1],alt=alt[1] if alt else None)
        r.add('Minimum EAC '+label,best[-1],alt=alt[-1] if alt else None)
        r.add('EAC capital at minimum '+label,best[3])
        r.add('EAC operations at minimum '+label,best[4])
        r.add('Resale at minimum '+label,best[2])
        if best[1]==len(work): r.note(label+' reaches its minimum at the last year supplied. Extend the data if a longer life is possible.')
    if len(mins)==2:
        pick=winner(*mins)
        r.results.insert(0,Result('Lower EAC',pick))
        r.note({'A':'Keep the defender for now.','B':'Replace now under the repeating-challenger assumption.','Tie':'The two costs tie.'}[pick])
    r.tab(['Asset','Year','Resale','EAC capital','EAC O&M','EAC total'],rows)
    r.note('Capital = (price + installation − resale) × A/P + resale × i. O&M = accumulated PW of expenses × A/P. Resale defaults to price × (1 − d)^year.')
    r.note('Minimum over the entered years. A tie within one schedule uses the earliest year. Ignore sunk costs. The comparison assumes a repeatable challenger.')
    return r

@topic('Replace','Preventive maintenance','Compare candidate intervals. For a block policy, use the given M(t) column when available.',
       [pick('model','Policy','Block cost','Block downtime','Age cost • normal life','Age downtime • normal life'),
        lst('cost','Preventive and failure costs (or durations)','50 100'),
        lst('t','Intervals to check','500000x6~100000','Use a list or start x count ~ increment without spaces.'),
        lst('mt','Block policy • supplied M(t) values','',optional=True),
        lst('normal','Normal lifetime • mean and standard deviation','1000000 100000',optional=True)],
       'constant interval replacement CIRP normal cdf reliability availability downtime cost PM')
def pm(v):
    age=v['model'].startswith('Age')
    down='downtime' in v['model']
    t,mt=v['t'],v['mt']
    require(t and min(t)>0 and len(v['cost'])==2 and min(v['cost'])>=0,'Use positive intervals and a pair of nonnegative costs or times.')
    require(not (age and mt),'Clear M(t) for age policies. They use the normal lifetime distribution.')
    if not mt:
        require(len(v['normal'])==2 and min(v['normal'])>0,'Enter the positive mean and standard deviation, or a block M(t) list.')
        mu,sd=v['normal']
    else: require(len(mt)==len(t) and min(mt)>=0,'Give one nonnegative M(t) for every interval.')
    cp,cf=v['cost']
    r=Report()
    rows=[]
    for j,h in enumerate(t):
        if not mt:
            z=(h-mu)/sd
            f=.5*math.erfc(-z/math.sqrt(2))
        else: f=mt[j]
        if age:
            expected=h*(1-f)+mu*f-sd*math.exp(-z*z/2)/math.sqrt(2*math.pi)
            numer=cp*(1-f)+cf*f
            denom=expected+(numer if down else 0)
        else:
            numer=cp+cf*f
            denom=h+(cp if down else 0)
        require(denom>0,'Check the lifetime model. Cycle length must be positive.')
        rows.append([h,f,numer,denom,numer/denom])
    best=min(rows,key=lambda z:z[-1])
    r.add('Best interval',best[0])
    r.add('Minimum downtime fraction' if down else 'Minimum cost per time',best[-1])
    r.add('F(t) at minimum' if age else 'M(t) at minimum',best[1])
    if down: r.add('Availability',1-best[-1],'ratio')
    r.tab(['t','F(t)' if age else 'M(t)','Numerator','Cycle','Rate'],rows)
    if age: r.note('Age policy uses E[min(T,t)] for a normal lifetime and weights preventive/failure events by survival/failure. Downtime mode adds expected repair duration to the cycle.')
    else:
        r.note('Block cost = (Cp + Cf × M)/t. Block downtime = (Tp + Tf × M)/(t + Tp).')
        if not mt: r.note('Using the lecture approximation M(t) ≈ normal CDF. This is not a full renewal calculation. Given counts take priority.')
        elif v['normal']: r.note('Using the supplied M(t). Normal parameters were ignored.')
    return r

@topic('Market','Purchase intentions','Match each survey response share with its observed conversion rate.',
       [fld('shares','Survey percentages','5 36','plist'),fld('conv','Conversion percentages','80 33','plist'),
        percent('aware','Awareness',60),percent('avail','Availability',100),fld('m','Population','',optional=True)],
       'market sales potential forecast intentions adoption')
def intents(v):
    a,b=v['shares'],v['conv']
    require(a and len(a)==len(b) and sum(a)<=1.000001,'Check the shares and matching conversion rates.')
    probs(*a,*b,v['aware'],v['avail'])
    p=sum(x*y for x,y in zip(a,b))
    q=p*v['aware']*v['avail']
    r=Report()
    r.rate('Potential share',p)
    r.rate('Forecast share',q)
    if v['m'] is not None: r.add('Expected buyers',v['m']*q)
    r.note('Sum share × conversion across categories. Multiply by awareness and availability without intermediate rounding. For joint reach, enter it once and set the other field to 100.')
    return r

def probs(*xs):
    require(all(0<=x<=1 for x in xs),'Enter percentages between 0 and 100.')

@topic('Market','Bass diffusion','Use adopters before the first period. Enter 3 for p = 0.03. No rounding between periods.',
       [fld('m','Market size',100000),fld('k','Prior adopters',5000),percent('p','Innovation p',3),percent('q','Imitation q',38),fld('n','Number of periods',1)],
       'sales forecast new adopters innovation imitation diffusion purchase')
def bass(v):
    m,k,p,q=v['m'],v['k'],v['p'],v['q']
    require(m>0 and 0<=k<=m,'Check market size and prior adopters.')
    probs(p,q)
    rows=[]
    for t in range(1,whole(v['n'])+1):
        z=p+q*k/m
        require(z<=1,'Purchase probability exceeds one. Check p and q.')
        new=z*(m-k)
        k+=new
        rows.append([t,pc(z),new,k])
    r=Report()
    r.add('New in last period',new)
    r.rate('Last purchase probability',z)
    r.add('Cumulative adopters',k)
    r.tab(['Period','Probability','New','Total'],rows)
    r.note('Probability = p + qK/M. New adopters = probability × (M − K). Add new adopters to K after each period.')
    return r

@topic('Market','ATAR • units & profit','Use the four percentages in the order shown.',
       [fld('m','Buying units',10000000),fld('f','Aware   trial   available   repeat (%)','40 20 70 20','plist'),
        fld('n','Units per repeater',1),fld('margin','Profit per unit',50)],'awareness trial availability repeat forecast market')
def atar(v):
    require(len(v['f'])==4,'Enter the four percentages.')
    probs(*v['f'])
    buyers=v['m']*math.prod(v['f'])
    units=buyers*v['n']
    r=Report()
    r.add('Units sold',units)
    r.add('Profit',units*v['margin'])
    r.add('Repeat buyers',buyers)
    r.note('Units = market × awareness × trial × availability × repeat × units per repeater. Profit = units × unit margin.')
    return r

@topic('Rates','Crossover IRR • two timelines','For nonuniform projects with a common study period, enter net signed flows including t = 0. Compare B minus A.',
       [marr(10),lst('a','A from t = 0','-1000 450 450 450'),lst('b','B from t = 0','-1500 720 700 600')],
       'incremental alternative break even crossover nonuniform opportunity pw aw')
def crossover(v):
    a,b,i=v['a'],v['b'],v['i']
    require(len(a)==len(b)>1,'Both timelines must have the same length including t = 0.')
    delta=[y-x for x,y in zip(a,b)]
    r=Report()
    r.add('Crossover IRR',[x*100 for x in all_rates(delta)],'%')
    r.add('PW difference B − A',pw(delta,i))
    r.add('Larger PW',winner(-pw(a,i),-pw(b,i)))
    for name,cf in [('A',a),('B',b)]:
        r.add('PW '+name,pw(cf,i))
        r.add('IRR '+name,[x*100 for x in all_rates(cf)],'%')
        r.add('AW '+name,pw(cf,i)*AP(i,len(cf)-1))
    r.tab(['t','A','B','B − A'],[[j,*row] for j,row in enumerate(zip(a,b,delta))])
    r.note('Crossovers solve PW(B) − PW(A) = 0. The larger-PW result compares only A and B. If both are optional, compare the winner with zero as well.')
    if not any(delta): r.note('Equivalent timelines at every rate.')
    return r

@topic('Accounts','Depreciation • one method','Compute charge, book value and accumulated depreciation for the year asked.',
       [pick('method','Method','Straight line','Declining balance'),fld('p','Original price',4000000),fld('yr','Elapsed years',5),
        fld('d','Declining rate (%)','',optional=True),lst('life','Straight line   ·   life   salvage','20 1000000',optional=True)],
       'SLD DBD book value asset charge depreciation expenses')
def depone(v):
    p,n=v['p'],whole(v['yr'],10000,0)
    r=Report()
    require(p>=0,'Use a nonnegative price.')
    if v['method'].startswith('Straight'):
        require(len(v['life'])==2,'Enter life and salvage.')
        N,s=v['life']
        require(whole(N,10000)>=n and 0<=s<=p,'Check the asset life, year and salvage.')
        a=(p-s)/N
        bv=p-a*n
        charge=a if n else 0.
        nex=a if n<N else 0.
        r.note('SLD charge = (price − salvage)/life. Book value = price − elapsed years × charge.')
    else:
        require(v['d'] is not None and 0<=v['d']<=100,'Use a rate between 0 and 100 percent.')
        d=v['d']/100
        bv=p*(1-d)**n
        charge=p*(1-d)**(n-1)*d if n else 0.
        nex=bv*d
        r.note('DBD book value = price × (1 − d)^year. The charge uses the book value at the start of the year.')
    r.add('Book value',bv)
    r.add('Charge during that year',charge)
    r.add('Accumulated depreciation',p-bv)
    r.add('Following year’s charge',nex)
    return r

TOPICS[-1].active=lambda v:{'p','yr','life' if v['method'].startswith('Straight') else 'd'}


# Extra course formats. The form and Main Calculator share these calculations.
# Field defaults are replaceable examples. No answer key is consulted.
def cash_line(r,title,v):
    r.add(title,v)
    r.results[-1].visible=str(money(v))

def split_row(values,n,label):
    require(len(values)==n,f'{label} needs {n} numbers in the order shown. Use 0 for a known zero.')
    return values

def quiz_report(name):
    r=Report()
    r.quiz=name
    r.matches=[]
    r.picks=[]
    r.chips=[]
    r.alerts=[]
    return r

@topic('Q17','Loan payments and balance',
       'Use this when you borrow money, make equal payments and need to know what you still owe. If the question says “use an EAR”, put that percentage in the effective rate box.',
       [fld('p','How much did you borrow?',5000000),
        fld('m','How many payments do you make each year?',26,hint='Every two weeks means 26. Twice a month means 24. Monthly means 12.'),
        fld('n','How many payments are there in the whole loan?',260,hint='For 10 years with 26 payments per year, enter 260 or 10*26.'),
        fld('k','How many payments have you already made?',52,hint='For the balance just after payment 52, enter 52. Leave this blank if you only need the payment.',optional=True),
        percent('ear','Effective annual rate, also called EAR',7.5,True),
        percent('apr','Nominal annual rate, if given',5.5,True),
        fld('freq','How often is nominal interest added each year?',365,hint='Enter 365 for daily, 12 for monthly or 4 for quarterly. Leave blank if only an effective rate is given.',optional=True)],
       'balance loan mortgage biweekly every two weeks fortnightly unpaid remaining payments EAR nominal effective daily',
       'A. 23887.81 B. 25010.36 C. 26164.28 D. 27349.21 | E. 3626900.85 F. 4206563.28 G. 4268875.66 H. 4307597.12')
def regular_loan(v):
    p,ear,apr=v['p'],v['ear'],v['apr']
    m=whole(v['m'],366)
    n=whole(v['n'],100000)
    k=whole(v['k'],n,0) if v['k'] is not None else None
    require(p>0,'Enter the original amount borrowed as a positive number.')
    require(ear is not None or apr is not None,'Enter the effective rate or the nominal rate, whichever the question gives.')
    require(all(0<=a<=5 for a in (ear,apr) if a is not None),'Check the annual rates. Enter 7.5 for 7.5%.')
    freq=whole(v['freq'],100000) if v['freq'] is not None else None
    if apr is not None and not freq and ear is None:
        raise InputError('How often is interest added? For example, enter 365 for daily interest.')
    derived=effective(apr,freq) if apr is not None and freq else None
    r=quiz_report('loan')
    used=ear if ear is not None else derived
    def amounts(rate):
        j=math.expm1(math.log1p(rate)/m)
        a=p/PA(j,n)
        b=None if k is None else (p if k==0 else a*PA(j,n-k))
        return j,a,b
    j,a,b=amounts(used)
    cash_line(r,'Each of the '+str(n)+' payments',a)
    if k is not None:cash_line(r,f'Balance just after payment {k}',b)
    r.rate('Interest between payments',j)
    r.note(f'Used {pc(used,6)} effective interest per year and {m} payments each year. The first payment is one period after borrowing.')
    if k is not None:r.note(f'{n-k} payments remain. The balance is their value immediately after payment {k}, using the unrounded payment.')
    if ear is not None and derived is not None and abs(ear-derived)>.00005:
        r.alerts.append(f'The two rates disagree. The calculation uses the stated {pc(ear,4)} effective annual rate. The nominal rate of {pc(apr,4)} compounded {freq} times a year would give {pc(derived,5)} effective.')
        _,alt,bal=amounts(derived)
        r.note('Only if the nominal rate applies instead, each payment would be '+str(money(alt))+(' and the balance would be '+str(money(bal)) if bal is not None else '')+'.')
    if ear is not None and apr is not None and not freq:
        r.note('Used the effective rate. To check it against the nominal rate, enter how often interest is added.')
    return r

@topic('Q18','How many years should I compare?',
       'Use this when several machines last different numbers of years. The first answer tells you when all the machines would finish a whole number of lives together. For an annual worth question, use the life of the model named in the question.',
       [lst('years','Years each model lasts, starting with A','4 6 7','If A lasts 4 years, B lasts 6 and C lasts 7, enter 4 6 7.'),
        raw('model','Which model does the annual worth question name?','B','Enter its letter. If you leave it blank, every model will be shown.',True)],
       'service life models repeated lives LCM years annual worth AW least common multiple',
       'A. 6 B. 28 C. 42 D. 84 | E. 4 F. 6 G. 7 H. 28')
def compare_years(v):
    ns=[whole(t,1000) for t in v['years']]
    require(2<=len(ns)<=26,'Enter the years of service for at least two models in A, B, C order.')
    label=v['model'].strip().upper()
    require(not label or (len(label)==1 and label in LET[:len(ns)]),'Choose a letter from A through '+LET[len(ns)-1]+'.')
    r=quiz_report('years')
    r.add('Years for repeated lives or common present worth',math.lcm(*ns))
    if label:r.add('Years for annual worth of model '+label,ns[LET.index(label)])
    r.note('For annual worth, use the number of years for the model you were asked about. '+', '.join(f'{LET[j]} lasts {n} years' for j,n in enumerate(ns))+'.')
    r.note('For repeated lives, use the smallest number of years that every model’s life divides into exactly.')
    r.year_list=ns
    return r

@topic('Q19','Resale value that makes costs equal',
       'For two machines, enter each row from left to right. The question asks how much the second machine must sell for to make both cost the same. You can leave the answer choices blank.',
       [lst('costs','Purchase prices of A and B','400000 600000'),
        lst('life','Years A and B last','5 9'),
        lst('upkeep','Yearly cost to run A and B','25000 35000'),
        fld('h','How many years will you compare?',5,hint='Use the study length, even when one machine has more years left.'),
        percent('i','Annual interest rate or MARR',8),
        fld('resale','Amount you get for A at the end of the study',0,hint='Enter 0 if A wears out with no resale value.',optional=True)],
       'salvage tie resale equivalent study period equal cost machines')
def equal_resale(v):
    a,b=split_row(v['costs'],2,'Purchase prices')
    na,nb=[whole(t,1000) for t in split_row(v['life'],2,'Years')]
    ma,mb=split_row(v['upkeep'],2,'Annual costs')
    h=whole(v['h'],min(na,nb))
    i=v['i']
    require(min(a,b,ma,mb)>=0,'Enter both prices and both yearly costs as positive amounts or zero.')
    require(v['resale'] is not None or h==na,'Machine A still has years left. Enter its resale amount at the study date.')
    sa=v['resale'] or 0.
    ca=a+ma*PA(i,h)-sa*PF(i,h)
    cb=b+mb*PA(i,h)
    target=(cb-ca)*FP(i,h)
    r=quiz_report('salvage')
    cash_line(r,f'Resale of B at the end of year {h} for equal costs',target)
    cash_line(r,'Cost of A in today’s dollars',ca)
    cash_line(r,'Cost of B today before its resale',cb)
    r.note(f'Compare {h} years at {pc(i,3)}. The yearly costs are paid at each year end. A sells for {money(sa)}. B has {nb-h} years left.')
    r.note(f'B costs less if it sells for more than {money(target)}. Below that amount, A costs less.' if target>=0 else 'B already costs less even at zero resale. The negative number represents a disposal cost.')
    r.note('If you must replace a machine during the study, use the Unequal lives & salvage calculator.')
    return r

@topic('Q20','Which project should I choose?',
       'Read each project across, starting with A. Put all the rows in one box. Each row has the price, money received each year, years of use and resale value. If there is no resale column, use the three-number setting.',
       [pick('layout','How many numbers are in each row?','4 including resale','3 without resale'),
        lst('rows','Project rows in order','300000 73000 6 0 300000 76000 7 0 300000 75000 8 0 300000 70000 9 0','Include 0 when a printed resale value is zero.'),
        percent('i','Annual rate or MARR',5)],
       'AW annual worth unequal lives project selection alternatives mutually exclusive winner net benefits')
def choose_project(v):
    size=int(v['layout'][0])
    x,i=v['rows'],v['i']
    require(len(x)%size==0 and 2<=len(x)//size<=26,'Check the row length. Use the same number of entries for each project and enter at least two projects.')
    rows=[]
    for j in range(0,len(x),size):
        p,b,n=x[j:j+3]
        s=x[j+3] if size==4 else 0.
        n=whole(n,1000)
        require(p>=0,'Use positive amounts for purchase prices.')
        aw=b-p*AP(i,n)+s*AF(i,n)
        rows.append((LET[j//size],p,b,n,s,aw))
    best=max(row[-1] for row in rows)
    leaders=[row[0] for row in rows if math.isclose(row[-1],best,rel_tol=1e-12,abs_tol=.00001)]
    r=quiz_report('projects')
    if len(leaders)>1:
        r.alerts.append('These projects tie for the highest annual worth. '+', '.join(leaders)+'.')
        r.add('Projects tied',', '.join(leaders))
    else:r.add('Selected project',leaders[0])
    for name,p,b,n,s,aw in rows:cash_line(r,'Annual worth of project '+name,aw)
    if best<0:r.alerts.append('Every project loses money at this rate. Choose none if that is allowed. The leading project is the least costly if you must choose one.')
    r.note(f'Compared each project over its own useful life at {pc(i,3)}, assuming each can be repeated. The highest yearly amount wins. The Table button shows how each row was read.')
    r.tab(['Project','Price','Annual benefit','Years','Resale','Annual worth'],rows)
    return r

@topic('Q21','Fill in a balance sheet from ratios',
       'Use this when cash, inventories and retained earnings are blank. Copy the groups below from the two statements. Enter 0 for an item worth zero. No answer choices are required.',
       [lst('ratios','Acid-test ratio and inventory turnover','1.5 4','These are the two ratios given in the question.'),
        lst('ages','Years since purchase, life of plant, final plant value, equipment rate (%)','10 30 1000000 5%','Enter 5% for equipment that loses 5% of its remaining value each year.'),
        lst('short','Accounts payable, notes payable and accrued expenses','600000 150000 1250000','Use the amounts under current liabilities.'),
        lst('assets','Accounts receivable, securities and prepaid expense','750000 1500000 500000'),
        lst('fixed','Original cost of land, plant and equipment','1500000 4000000 2500000'),
        fld('long','Total long-term liabilities',1000000,hint='Use the total once. You can add the parts here, for example 250000+750000.'),
        lst('shares','Preferred shares and common shares','3000000 3500000'),
        lst('income','Sales and final net income','6000000 1197596','Use the last net income line, including any extraordinary gain.'),
        fld('before','Net income before extraordinary items',897596,hint='Only needed if you also want to check the return without the one-time gain.',optional=True)],
       'accounting cash inventory turnover acid test ratio retained earnings balance sheet return on equity ROE depreciation',
       '9929381 10996842 11663186 12371696 | 871186 1214381 1496842 2466696 | 2 2.5 3 3.5 | 9.977% 11.224% 12.637% 14.976%')
def fill_sheet(v):
    q,t=split_row(v['ratios'],2,'Ratios')
    age,life,sal,dep=split_row(v['ages'],4,'Age, life, resale and equipment rate')
    life=whole(life,1000)
    age=whole(age,1000,0)
    cl=sum(v['short'])
    ar,sec,pre=split_row(v['assets'],3,'Receivables, securities and prepaid expense')
    land,plant,equip=split_row(v['fixed'],3,'Land, plant and equipment')
    sales,net=split_row(v['income'],2,'Sales and final net income')
    capital=sum(v['shares'])
    debt=v['long']
    require(t>0 and cl>0 and q>=0 and 0<=dep<=100 and 0<=sal<=plant and min(land,equip,debt,ar,sec,pre,sales)>=0,'Check the ratios, total current liabilities, plant value and depreciation rate.')
    cash=q*cl-ar-sec
    inventory=sales/t
    ca=q*cl+inventory+pre
    bldg=plant-(plant-sal)*min(age,life)/life
    mach=equip*(1-dep/100)**age
    la=land+bldg+mach
    assets=ca+la
    equity=assets-cl-debt
    r=quiz_report('sheet')
    if cash<-.005:r.alerts.append('The implied cash is negative. Check the acid-test ratio, receivables and securities before using these results.')
    if equity<=0:r.alerts.append('Equity is zero or negative. Check the debt amounts and any repeated totals.')
    cash_line(r,'Total assets',assets)
    current_input=v.get('current_input',False)
    cash_line(r,'Common shares' if current_input else 'Retained earnings',equity-capital)
    if current_input:r.add('Acid-test ratio (quick ratio)',q)
    else:r.add('Current ratio',ca/cl)
    r.rate('Return on equity using final net income',divide(net,equity))
    items=[('Cash',cash),('Inventories',inventory),('Total current liabilities',cl),('Total current assets',ca),
           ('Plant depreciation to subtract',plant-bldg),('Net building and plant',bldg),
           ('Equipment depreciation to subtract',equip-mach),('Net equipment',mach),
           ('Total long-term assets',la),('Total liabilities',cl+debt),
           ('Total owners’ equity',equity),('Total liabilities and equity',cl+debt+equity)]
    for name,amount in items:cash_line(r,name,amount)
    if current_input:r.note('Current assets equal the current ratio times current liabilities. Subtract inventory and prepaid expenses before dividing by current liabilities to find the acid-test ratio.')
    r.note(f'The acid-test ratio is {fmt(q)}. Cash equals quick assets less receivables and securities. Inventory equals sales divided by turnover.')
    r.note('Land keeps its value. The plant loses an equal amount every year. Equipment loses a percentage of its remaining value. Subtract liabilities from assets to get total equity, then subtract the two known equity amounts to fill the missing one.')
    if v.get('before') is not None and equity:
        r.rate('Return on equity before extraordinary items',v['before']/equity)
        r.note(f'Final income of {money(net)} gives {pc(net/equity,3)}. Excluding the one-time gain gives {pc(v["before"]/equity,3)}.')
    r.tab(['Balance sheet line','Amount'],items)
    return r

QUIZ_FORMS=(regular_loan,compare_years,equal_resale,choose_project,fill_sheet)

# Guided choice matching. A choice is never used to fit an input or alter a solution.
@dataclass
class Match:
    status: str
    headline: str
    why: str
    indexes: tuple=()

def option_value(t,unit=''):
    if t=='?': return None
    if re.fullmatch('[A-Za-z<>=]+',t):
        return t.upper().replace('>','').replace('<','')
    x=scalar(t)
    return x/100 if unit=='ratio' and '%' in t else x

def distance(x,y):
    if x==y: return 0.
    if x is None or y is None or isinstance(x,str) or isinstance(y,str): return math.inf
    if x*y<0: return math.inf
    return abs(x-y)/max(abs(x),abs(y),1e-12)

def round_ok(t,x,y):
    if isinstance(x,str) or isinstance(y,str) or y is None: return False
    t=t.replace(',','').strip('$%+-')
    if not re.fullmatch(r'\d*\.?\d+',t): return False
    places=len(t.split('.')[1]) if '.' in t else 0
    return abs(x-y)<=.50000001*10**(-places) and distance(x,y)<=.025

def one_match(result,x,other,opts):
    label=result.name
    if x is None: return Match('CHECK',label,'Undefined result. Review the inputs.')
    vals=[option_value(t,result.unit) for t in opts]
    def candidates(z):
        if z is None: return []
        res=[]
        for j,y in enumerate(vals):
            if y is None or ('%' in opts[j] and result.unit not in ('%','ratio')): continue
            if '$' in opts[j] and result.unit in ('%','ratio'): continue
            d=distance(z,y)
            if d<=.005 or round_ok(opts[j],z,y):
                res.append((d,j))
        return sorted(res)
    eq,tb=candidates(x),candidates(other)
    ref=result.display(x)
    detail=f'{label} = {ref}'
    if other is not None and distance(other,x)>1e-10: detail+=f'   •   {result.table_label} {result.display(other)}'
    if not eq and not tb:
        return Match('NO MATCH',label+'  =  '+ref,'Check the sign, units, period and result number. No close option.')
    def contenders(data):
        if not data: return set()
        best=data[0][0]
        return {j for gap,j in data if gap<=max(1e-10,best*1.5+1e-9)}
    ids=contenders(eq)|contenders(tb)
    def name(j):
        value=opts[j]+('%' if result.unit=='%' and '%' not in opts[j] else '')
        if label=='Selected project': value='Project '+value if value.upper()!='NONE' else 'Do nothing'
        return 'Choice '+LET[j]+'  →  '+value
    if len(ids)>1:
        return Match('CHECK','   or   '.join(name(j) for j in sorted(ids)),detail+'   •   Close alternatives or different rounding methods. Check which method was requested.')
    j=next(iter(ids))
    tag='MATCH' if eq else 'CHECK'
    reason='equation'
    gap=eq[0][0] if eq else tb[0][0]
    if not eq: reason=result.table_label+' only' 
    if gap>.005: tag='CHECK'
    if eq and gap>.001 and not round_ok(opts[j],x,vals[j]): tag='CHECK'
    if isinstance(x,str): reason='same order or project'
    else:
        if eq and tb and tb[0][0]<gap:
            reason='closer to '+result.table_label+' value'
            gap=tb[0][0]
        reason+=', exact' if gap<1e-12 else ', within 0.001%' if gap<.00001 else f', {gap*100:.3f}% off'
    return Match(tag,name(j),detail+'   •   '+reason,(j,))

def guided_matches(r,options,target=''):
    if not options.strip(): return []
    groups=options.split('|')
    if target.strip():
        seq=[whole(scalar(n),len(r.results))-1 for n in tokens(target)]
        require(len(seq)==len(groups),'Use one result number per choice group. Clear the result numbers to start at 1.')
    else: seq=list(range(len(groups)))
    require(len(groups)<=len(r.results),'Too many choice groups for these results. Review the output numbers.')
    out=[]
    for idx,(k,group) in enumerate(zip(seq,groups)):
        opts=tokens(group)
        if not opts: continue
        require(1<=len(opts)<=26,'Use up to 26 choices per group.')
        z=r.results[k]
        prefix=('Group '+str(idx+1)+'   •   ') if len(groups)>1 else ''
        if isinstance(z.x,list):
            if not z.x:
                out.append(Match('NO MATCH',prefix+z.name,'There are no roots in this range.'))
                continue
            rows=[one_match(z,x,None,opts) for x in z.x]
            seen=[m.indexes[0] for m in rows if m.indexes]
            if len(set(seen))<len(seen):
                out.append(Match('CHECK','Two roots map to the same choice','Check the precision of the options and the requested roots.'))
                continue
        else: rows=[one_match(z,z.x,z.table,opts)]
        for m in rows:
            m.headline=prefix+m.headline
            out.append(m)
    return out

# Broad calculator for unknown setups. The formula library comes from the midterm.
# Keep per-choice winners, not one vote per near-duplicate recipe.
FILTERS=['Any formula','Present worth','Annual worth','Future worth','Interest rate','Payback / count',
         'Depreciation','Bond','Arithmetic gradient','Geometric growth','Factors','Perpetuity']
LOOSE=Calc('Find','Advanced Calculator','Unsure which formula? Use one numeric question at a time. If you know the topic, open it instead for direct matching.',
   [pick('filter','What is requested?',*FILTERS),
    fld('rates','Rates in %','15','plist','8 means 8%. Leave empty if there are none.',True),
    lst('am','Amounts','28000 5000 3000','Positive magnitudes for ordinary formulas. Keep signs and order for timelines.',True),
    lst('ns','Periods / counts','10','Use actual periods, excluding labels and calendar dates.',True),
    pick('split','Compounding','As entered','Also try nominal splits','Also try continuous')],None,kw='guesser Main Calculator auto choices unknown multiple choice best fit')
LOOSE.options='-2164 25094 5800 12000'
LOOSE.target=''

def filter_ok(key,title,kind):
    pats=['',r'\bpw\b|^p[ ,=]|present|price|capitalized',r'\baw\b|^a[ ,=]|recovery|annual|a_total|withdrawal|deposit a ',
          r'\bfw\b|^f[ ,=]|future|-> f|grow', '', '',r'depreciation|book value|declining|straight-line',r'bond',
          r'arithmetic|gradient deposits|increasing gradient|decreasing gradient',r'geometric|growth', '',r'forever|perpetuit|capitalized|infinite']
    j=FILTERS.index(key)
    if j in (4,5,10): return kind=={4:'%',5:'n',10:'f'}[j]
    return j==0 or re.search(pats[j],title.lower()) is not None

def extra_recipes(am,rs,ns):
    from itertools import permutations
    more=[]
    def offer(kind,title,value,used,why):
        def fn(txt): return value,why if txt else None
        more.append((kind,title,fn,used))
    if len(am)==4 and not ns and not rs and min(am)>=0:
        for z in ratio_report(*am).results[:2]:
            if z.x is not None: offer('n',z.name,z.x,4,'Assumes CA, long-term assets, CL, long-term liabilities, in that order.')
    if 2<=len(am)<=180 and min(am)<0<max(am):
        for x in all_rates(am):
            offer('%','IRR of the signed timeline',x,len(am),'Amounts in order from t=0. Use Q2 to see every root.')
        for i in rs:
            for label,x in zip(['Precise','Approximate'],err_rates(am,i)):
                if x is not None: offer('%',label+' ERR of timeline at '+pc(i),x,len(am),'Signed amounts starting at t=0. Q7 shows the balance schedule.')
            if am[0]<0:
                for label,k in [('Simple',0),('Discounted',i)]:
                    x=payback(am,k)
                    if x is not None: offer('n',label+' payback of timeline',x,len(am),'Fraction of recovery year included.')
    if len(am)==3:
        for p,a,c in permutations(am):
            for i in rs:
                for n in ns:
                    if i>0:
                        fx=lambda:p+a/i+c*AF(i,n)/i
                        for x in (fx(),tabval(fx)):
                            if x is not None: offer('$','Infinite PW with rework',x,3,f'First {p:g}, annual {a:g}, rework {c:g} every {n:g} at {_ps(i)}.')
    if len(am)==2:
        for p,w in permutations(am):
            if p<=0: continue
            for n in ns:
                if n!=int(n) or n>180: continue
                z=ann_rates(p,w,int(n))
                for x in z: offer('%','Uniform IRR',x,2,f'Price {p:g}, annual {w:g}, N={n:g}.')
                for i in rs:
                    a=(p+w)/PA(i,n)
                    why=f'Assumes cost {p:g}, known PW {w:g}, N={n:g}, MARR {_ps(i)}.'
                    offer('$','Annual revenue from known PW',a,2,why)
                    for x in ann_rates(p,a,int(n)): offer('%','IRR from known PW',x,2,why)
    return more

def broad(v,options):
    am,base,ns=v['am'],v['rates'],v['ns']
    require(am or base,'Enter rates, amounts, or both.')
    require(len(am)<=8 and len(base)<=4 and len(ns)<=6,'Advanced Calculator allows 8 amounts, 4 rates and 6 counts. Use a guided topic for longer inputs.')
    require(all(0<n<=2000 for n in ns) and all(-1<r<=5 for r in base),'Use positive counts up to 2000 and rates above −100% up to 500%.')
    require('|' not in options,'Advanced Calculator takes one group. For multiple results, use a guided topic.')
    opts=tokens(options)
    require(1<=len(opts)<=26,'Enter the numeric choices in order. For a calculation alone, select a specific topic.')
    vals=[option_value(t) for t in opts]
    require(all(x is None or isinstance(x,(int,float)) for x in vals),'Use numeric options. Use Q4 for rankings or Q8 for project letters.')
    rs=list(base)
    if v['split'].endswith('splits'): rs+=[r/m for r in base for m in MSET]
    if v['split'].endswith('continuous'): rs+=[math.expm1(r) for r in base]
    rs=list(dict.fromkeys(rs))
    require(len(rs)<=20 and len(am)*max(len(ns),1)**3*max(len(rs),1)<=2500,'Too many combinations. Narrow the inputs or use a specific calculator.')
    # A signed stream with no other inputs is a strong cue for an IRR question.
    if len(am)>=2 and min(am)<0<max(am) and not base and not ns and v['filter'] in ('Any formula','Interest rate'):
        r=irr_report(dict(cf=am,scope='All above −100%',i=None))
        r.matches=guided_matches(r,options)
        r.notes.insert(0,'Interpreted as signed flows from t = 0, seeking IRRs. Use Q2 to restrict the range.')
        for m in r.matches:
            if m.status=='MATCH': m.status='BEST FIT'
        return r
    recipes=extra_recipes(am,base,ns)
    workload=len(am)*(len(am)-1)*max(1,len(rs))*max(1,len(ns))**2
    try:
        recipes+=formula_recipes(am,rs,ns,True,True,workload<=1600,workload<=450,base)
    except ArithmeticError as e:
        raise InputError('These values exceed a search formula. Use a guided topic for this rate or time range.') from e
    best={}
    tested=0
    try:
        for kind,title,fn,used in recipes:
            if not filter_ok(v['filter'],title,kind): continue
            tested+=1
            speculative=any(k in title.lower() for k in ['compounded','times/yr','partial','nominal','first payment now','coupon now','first coupon now','continuous','periods each year'])
            for table in (False,True):
                TBL[0],MISS[0]=table,False
                try:
                    value=_cv(kind,fn(False)[0])
                    if (table and MISS[0]) or not math.isfinite(value): continue
                except (ValueError,ArithmeticError,TypeError): continue
                for j,y in enumerate(vals):
                    if y is None or ('%' in opts[j] and kind!='%') or ('$' in opts[j] and kind!='$'): continue
                    d=distance(value,y)
                    if d>.005: continue
                    score=d+.001*max(0,len(am)-used)+.0004*speculative+.00001*table
                    if j not in best or score<best[j][0]:
                        best[j]=(score,d,used,value,title,fn,table)
    finally: TBL[0]=False
    r=Report()
    ranked=sorted(best,key=lambda j:best[j][0])
    if not ranked:
        r.matches=[Match('NO MATCH','No close choice','Check signs, periods, and units. Try a guided topic.')]
    else:
        a=ranked[0]
        score,d,u,x,name,fn,tb=best[a]
        rivals=[j for j in ranked[1:] if best[j][0]-score<.00065]
        if rivals:
            r.matches=[Match('CHECK','Close fits   •   '+' / '.join(LET[j] for j in [a]+rivals),'Several setups work. Choose a topic or narrow the requested quantity.')]
        else:
            r.matches=[Match('CHECK' if u<len(am) or d>.001 else 'BEST FIT','Choice '+LET[a]+'  →  '+opts[a],f'{name} → {fmt(x)}   •   {d*100:.4g}% off. Uses {u} of {len(am)} amounts.',(a,))]
        for j in ranked[:4]:
            score,d,u,x,name,fn,tb=best[j]
            try:
                TBL[0]=tb
                expr=fn(True)[1] or ''
            except (ValueError,ArithmeticError,TypeError): expr=''
            finally: TBL[0]=False
            r.extra.append(('head',f'{LET[j]}   {opts[j]}    •    {fmt(x)}    •    {d*100:.4g}% off'))
            r.extra.append(('body',name+('   [table]' if tb else '')))
            if expr: r.extra.append(('muted',expr))
    r.note(f'{tested:,} candidate formulas. Up to four distinct choices shown. BEST FIT is a guess. It may use an unintended rate, timing, or role.')
    r.note('Score = relative error + 0.10 percentage points per unused amount, 0.04 for selected extra assumptions and 0.001 for table rounding. Signs must agree. The window is 0.5%.')
    if workload>450: r.note('Some multi-period combinations were skipped. Use a dedicated topic.')
    return r

# Main Calculator. Each hypothesis describes the givens before any option is
# inspected. Answer groups are scored together under a single interpretation.
import itertools
from collections import namedtuple


AUTO=Calc('Find','Main Calculator','Enter the amounts, lengths of time and percentages for the part you want to solve. The examples below show how.',
    [raw('given','Numbers from the question','28000 5000 3000 10 15%','Example   28000 5000 3000 10 15%'),
     raw('words','Words from the question','','Optional. Try words such as “annual cost” or “both IRRs”.',True)],None,
    kw='help unknown auto guesser numbers')
AUTO.options='-2164 25094 5800 12000'
AUTO.target=''
LOOSE.title='Advanced Calculator • separate boxes'
Piece=namedtuple('Piece','x kind')
Hyp=namedtuple('Hyp','score hits setup jump risky')
Hit=namedtuple('Hit','key index title shown error')

# Filled only by the example selector and the regression tests.
AUTO_EXAMPLES = (
    '500000 3500000 500000 1500000',
    '30 30 -110 -110 40 130',
    '135 190 5 11 2 3.5 7 55 5',
    '2200 600 20 1500 400 10 700 10 2500 500 20 20 8',
    '5000000 8000000 200000 50000 10 30 2000000 2500000 6',
    '166224 10 20 600000 20 10',
    '15000 -65000 0 50000 11',
    '20 936496 110000 1165896 130000 8 11 7 8.5 10 11 7.5 7 10 7 9 7.5 6 12 10.5 8.5 6.5 9 8.5',
)
START=[
 ('value','Which type of question are you answering?'),
 ('body','Your exam has 8 multiple-select questions and 4 multiple-choice questions. Choose the type on the left for each question. Clear starts the next question in Multiple select.'),
 ('body','To practise with a photo, open Examples and scroll down to its four-digit image number. The calculator fills in the boxes so you can see exactly what to type.'),
 ('head','WHEN YOU CAN SELECT SEVERAL ANSWERS'),
 ('body','If you see one list, type all the choices in one row. For example, open Q2 under Examples. B + G means both rates work for the same amounts. If you see buttons with different meanings, choose the wording that fits the question before you select an answer.'),
 ('body','If each part has its own choices, click Add answer group for the next part. For example, enter 6 28 42 84 for A through D and E. 4 6 7 28 for E through H. Open Q18 to see the two answers.'),
 ('head','WHEN YOU CAN SELECT ONLY ONE ANSWER'),
 ('body','Choose Multiple choice. If two answers depend on different assumptions, the calculator will ask you to check the wording. It cannot judge statements you skipped with ?.'),
 ('head','WHAT GOES IN EACH BOX?'),
 ('body','Read one part of the question at a time. In the first box, type the money amounts, how long something lasts and any percentages, in the order you read them. Put a space between numbers. If Question 4 says a machine lasts 5 years, you need the 5 because it tells you how long it lasts. The 4 only tells you which question you are on.'),
 ('head','ONE EXAMPLE'),
 ('body','Suppose you buy a machine for $28,000, save $5,000 each year and sell it for $3,000 after 10 years. The question gives an interest rate of 15%. Since it describes the yearly savings in one sentence, type 5000 once and include the 10 years.'),
 ('label','Numbers from the question'),('value','28000 5000 3000 10 15%'),
 ('label','Answer choices'),('value','-2164   25094   5800   12000'),
 ('body','In the second box, type the choices in the order shown, starting with A. In this example, the first choice is negative, so keep its minus sign. Leave the last box blank if you are unsure and press Enter.'),
 ('head','READ THE RESULT'),
 ('body','BEST FIT means a calculation matched the choices. Read how the calculator used your numbers before choosing it. If CHECK appears, compare the explanation with the question. If several answers fit, click the wording that matches. If you see NO MATCH, check your numbers and try clearing the optional words.'),
 ('head','What if there is a table or a drawing with years on it?'),
 ('body','If the question shows money moving in or out each year, enter one amount for today and one for each year after that. Year 0 means today. Money you spend gets a minus sign. Money you receive is positive. If nothing happens in a year, type 0 to keep the later amounts in the right years.'),
 ('body','Suppose you pay $1,000 today, receive $300 after one year, receive nothing in year 2 and receive $900 in year 3. Type -1000 300 0 900. Leave out the labels 0, 1, 2 and 3 above the amounts. If the question also gives 8% interest, put 8% after the amounts.'),
 ('body','If the table compares two machines, read across each row from left to right before moving down. If both cost $500, enter 500 twice because each machine has its own price.'),
 ('muted','Press F1 to see more examples. Use Clear when you start another question.')
]

def read_pieces(s):
    s=clean(s).lower()
    s=re.sub(r"(?<=\d)\s*\b(?:th|st|nd|rd)\b","",s)
    s=re.sub(r"(?<=\d)\s+mg?\b","",s)
    def expand(m):
        try: return " ".join(map(str,series(m[0])))
        except Exception as exc: raise InputError("Check the repeated series. Example 100x5 gives five payments of 100.") from exc
    s=re.sub(r'(?<![\w.])[-+]?\d+(?:\.\d+)?x\d+(?:~[-+]?\d+(?:\.\d+)?)?(?!\w)',expand,s)
    def arithmetic(m):
        try: return str(scalar(m[0]))
        except Exception as exc: raise InputError("Check the expression, for example 6/12 or 200+150.") from exc
    s=re.sub(r'(?<![\w.])[-+]?\d+(?:\.\d+)?(?:[/*+]\d+(?:\.\d+)?)+(?!\w)',arithmetic,s)
    s=re.sub(r'\b(\d+(?:\.\d+)?)k\b',lambda m:str(float(m[1])*1000),s)
    s=re.sub(r'(?:year|t)\s*=?\s*\d+\s*:?\s*no (?:cash )?flow',' 0 ',s)
    s=re.sub(r'(?<=\d)\s*(?:yrs?|years?)\s*old\b',' years',s)
    s=re.sub(r'(?<=\d)yrs?\b',' years',s)
    s=re.sub(r'(?<=\d)years?\b',' years',s)
    # Ignore labels common in a copied question, including t=0, Q3 and model numbers.
    s=re.sub(r'\b(?:q(?:uestion)?\s*\d+|\d+\s*(?:pts?|points?)|[a-z]{2,}-\d+|t\s*=\s*\d+)\b',' ',s)
    s=re.sub(r'\byear\s+\d+\s*[:=]',' ',s)
    s=re.sub(r'(?<=\d)\s*(?:per\s*cent|percent)\b','%',s)
    s=re.sub(r'(?<=\d)\s+%', '%',s)
    s=re.sub(r'\$\s+', '$',s)
    s=re.sub(r'(\d)\s*[-–]\s*(years?|yrs?|months?)\b',r'\1 \2',s)
    pattern=r'(?<![\w.])([-+]?\$?[-+]?(?:\d{1,3}(?:,\d{3})+(?!\d)|\d+)(?:\.\d+)?(?:e[+-]?\d+)?%?|[-+]?\$?\.\d+%?)(?!\w)'
    out=[]
    for m in re.finditer(pattern,s):
        tok=m[1]
        x=scalar(tok)
        after=s[m.end():].lstrip()
        before=s[:m.start()].rstrip()
        kind='r' if '%' in tok else 'a' if '$' in tok else ''
        if not kind and re.match(r'(?:years?|yrs?|months?|quarters?|periods?|payments?)\b',after): kind='n'
        if not kind and re.match(r'(?:million|thousand|dollars?)\b',after): kind='a'
        if not kind and re.search(r'\b(?:marr|rate|interest)\s*(?:(?:is|of|=)\s*)?$',before): kind='r'
        if before.endswith('(') and after.startswith(')') and kind=='a': x=-abs(x)
        if kind=='a' and re.search(r'(?:disbursement|paid|pay|outflow)(?: of)?\s*$',before): x=-abs(x)
        out.append(Piece(x,kind))
    require(out,'Enter the values in the problem, for example 1000 5 8%.')
    require(len(out)<=200,'Use up to 200 numbers at a time. Split long tables by project.')
    return out

def read_groups(s):
    groups=[]
    for g in re.split(r'[|\n]+',clean(s)):
        if not g.strip(): continue
        g=re.sub(r'(?i)(?<!\w)[a-z][):.]\s*','',g)
        g=re.sub(r'(?i)none of (?:the )?above','?',g)
        g=re.sub(r'(?i)\bproject\s+([a-z])\b',r'\1',g)
        g=re.sub(r'\s*([<>])\s*',r'\1',g)
        g=re.sub(r'\$\s+','$',g)
        g=re.sub(r'(?<=\d)\s+%', '%',g)
        g=re.sub(r'\(([\d,.]+)\)',r'-\1',g)
        # Grouped thousands take precedence over unspaced comma separators.
        g=re.sub(r'(?<=\d),(?=\d{3}(?:\D|$))','',g)
        words=tokens(g.replace(',',' '))
        require(1<=len(words)<=26,'Each part takes up to 26 choices. Use Add answer group to start another part.')
        try:
            vals=[option_value(x) for x in words]
        except Exception as ex: raise InputError('Enter just the choices in printed order, like 150 175 200 225. Use ? for a text option.') from ex
        require(any(x is not None for x in vals),'Enter at least one actual choice.')
        groups.append((words,vals))
    require(groups,'Enter the answer choices in the second box, in order. Example   150 175 200 225')
    require(len(groups)<=8,'Use up to eight groups or split the question into smaller parts.')
    return groups

# A short copied phrase can disambiguate two legitimate calculations.
CLUES=[
 (r'precise|exact err',r'precise','Precise ERR'),(r'approx',r'approx','Approximate ERR'),
 (r'increment',r'increment','Incremental IRR'),(r'\berr\b|external rate',r'\berr\b','ERR'),
 (r'\birrs?\b|internal rate',r'\birr|yield','IRR'),
 (r'payback|recover the cost',r'payback','Payback'),
 (r'current ratio',r'current ratio','Current ratio'),(r'equity ratio',r'equity ratio','Equity ratio'),
 (r'quick ratio|acid',r'quick|acid','Quick ratio'),
 (r'book value|deprecia',r'book value|deprecia|balance charge','Book value'),
 (r'annual (?:revenue|income)',r'annual revenue','Annual revenue'),
 (r'salvage|resale',r'resale|salvage','Salvage'),
 (r'\baw\b|annual worth|annual cost|annual equivalent',r'\baw\b|annual cost|annual worth|recovery','Annual worth'),
 (r'\b(?:npv|pw|pv)\b|present|today',r'\bpw\b|present|^p |price|capitalized','Present worth'),
 (r'\b(?:fw|fv)\b|future|accumulat',r'future|\bfw\b|^f |at t=n','Future worth'),
 (r'effec|\bear\b',r'effective','Effective rate'),(r'payment|installment',r'payment|^a |deposit','Payment'),
 (r'coupon|bond',r'bond|coupon|yield','Bond'),(r'perpetu|forever|infinite',r'infinite|perpetui|capitalized','Infinite life'),
 (r'gradient|increas|decreas',r'gradient|growing','Gradient')]
def clue_for(words):
    return next(((re.compile(pattern,re.I),name) for query,pattern,name in CLUES if re.search(query,words.lower())),(None,''))
def shortnums(xs): return '  '.join(fmt(x) for x in xs)
def isperiod(x): return 1<=x<=1200 and int(x)==x

def option_gaps(x,unit,group):
    opts,vals=group
    if x is None or (not isinstance(x,str) and (isinstance(x,complex) or not math.isfinite(x))): return []
    ans=[]
    for j,(t,y) in enumerate(zip(opts,vals)):
        if y is None or ('$' in t and unit in ('%','ratio','n','f')): continue
        if '%' in t and unit not in ('%','ratio'): continue
        if unit=='ratio' and '%' in t: y/=100
        d=distance(x,y)
        if d<=.005 or (d<=.02 and round_ok(t,x,y)): ans.append((d,j))
    # Keep a close tie, but don't let a loose tolerance create a second choice
    # when this very calculation lands essentially on another one.
    if len(ans)>1:
        best=min(ans)[0]
        ans=[(d,j) for d,j in ans if d<=max(1e-7,best*2)]
    return sorted(ans)

class Search:
    def __init__(self,given,choices,words):
        self.p=read_pieces(given)
        self.x=[a.x for a in self.p]
        self.groups=read_groups(choices)
        self.G=len(self.groups)
        # Formulas are narrowed only by the optional requested phrase. A phrase
        # that appears among the givens may describe an input instead.
        self.clue,self.clue_name=clue_for(words or re.split(r'\b(?:find|calculate|determine|identify)\b',given,flags=re.I)[-1] if re.search(r'\b(?:find|calculate|determine|identify)\b',given,re.I) else words)
        self.words=(words+' '+given).lower()
        self.top={}
        self.direct=None
        self.attempts=0
        self.hints=[]
        self.text=any(isinstance(y,str) for _,vals in self.groups for y in vals)
        self.bound=False

    def keep(self,h):
        key=tuple((z.key,z.index) for z in h.hits)
        if key not in self.top or self.top[key].score>h.score:
            self.top[key]=h

    def submit(self,results,setup,prior=0,jump=None,risk=False):
        """Match distinct outputs to groups. Only compare quantities that agree
        in sign and units. Grouped proposals must account for all parts."""
        if not results: return
        self.attempts+=1
        options=[]
        for k,group in enumerate(self.groups):
            possible=[]
            for j,z in enumerate(results):
                if isinstance(z.x,list) or z.x is None: continue
                score=0
                if self.G==1 and self.clue and not self.clue.search(z.name): continue
                if self.G>1 and j!=k: score+=.35
                for mode,x in [('exact',z.x),(z.table_label,z.table)]:
                    if x is None: continue
                    for d,idx in option_gaps(x,z.unit,group):
                        adj=min(3.5,d*650)+(.035 if mode!='exact' else 0)
                        name=z.name
                        shown=z.display(x)+(' ('+mode+')' if mode!='exact' else '')
                        possible.append((score+adj,j,Hit(k,idx,name,shown,d)))
            if not possible: return
            # Keep distinct alternatives, including disagreements between table and equation.
            candidates={}
            for cost,j,h in sorted(possible,key=lambda v:v[0]):
                candidates.setdefault((j,h.index),(cost,j,h))
            options.append(list(candidates.values())[:5])
        partial=[(0,(),())]
        for row in options:
            partial=sorted(((s+c,seen+(j,),hits+(hit,)) for s,seen,hits in partial
                            for c,j,hit in row if j not in seen),key=lambda f:f[0])[:10]
        for cost,seen,hits in partial:
            self.keep(Hyp(prior+cost,hits,setup,jump,risk))

    def model(self,j,v,setup,prior=0,limit=None,risk=False):
        try:
            report=TOPICS[j-1].fn(v)
            self.submit(report.results[:limit],setup,prior,j,risk)
        except (ArithmeticError,ValueError,InputError,TypeError,IndexError): pass

    def timeline(self,values,rate,penalty,guess=False):
        if len(values)<2 or not min(values)<0<max(values): return
        description='Flows from today: '+shortnums(values)
        if rate is not None: description+='   •   MARR '+_ps(rate)
        if guess: description+='   •   Payment signs inferred. Check the minus signs.'
        if self.G==1 and (not self.clue or self.clue.search('IRR')):
            roots=all_rates(values) if len(values)<=181 or changes(values)==1 else []
            hits=[]
            tied=False
            for x in roots:
                if 'positive' in self.words and x<=0: continue
                near=option_gaps(100*x,'%',self.groups[0])
                if not near: continue
                if len(near)>1 and near[1][0]<=1.5*near[0][0]+1e-10: tied=True
                d,j=near[0]
                hits.append(Hit(0,j,'IRR',pc(x,5),d))
            if hits and len({h.index for h in hits})==len(hits):
                self.keep(Hyp(penalty+sum(min(3,h.error*650) for h in hits)-1.5*(len(hits)-1)+(2.35 if rate is not None and changes(values)>1 and not self.clue else 0),
                              tuple(sorted(hits,key=lambda h:h.index)),description,2,guess or tied))
        if rate is not None and -1<rate<=2:
            precise,approx=err_rates(values,rate)
            r=Report()
            r.rate('Precise ERR',precise)
            r.rate('Approximate ERR',approx)
            r.add('PW of timeline',pw(values,rate))
            r.add('Annual worth',pw(values,rate)*AP(rate,len(values)-1))
            r.add('Future worth',pw(values,rate)*FP(rate,len(values)-1))
            if values[0]<0:
                r.add('Discounted payback',payback(values,rate),'n')
            self.submit(r.results,description,penalty,7,guess)
        if values[0]<0:
            self.submit([Result('Simple payback',payback(values),'n')],description,penalty,12,guess)

    def try_streams(self):
        p,x=self.p,self.x
        rates=[j for j,z in enumerate(p) if z.kind=='r']
        if len(rates)>1 or len(x)<2: return
        candidates=rates if rates else [None]+[j for j in (len(x)-1,0) if len(x)>2 and p[j].kind=='' and 0<x[j]<=50]
        for ri in candidates:
            cf=[v for j,v in enumerate(x) if j!=ri]
            rate=x[ri]/100 if ri is not None else None
            if len(cf)>=6 and len(cf)%2==0 and cf[::2]==list(range(len(cf)//2)):
                cf=cf[1::2]
            # Printed signs are binding. In their absence try a contiguous block
            # of payments. Require closer agreement when signs are inferred.
            if min(cf)<0:
                signs=[(cf,0)]
            elif len(cf)<=10 and max(cf)>0:
                signs=[]
                for start in range(len(cf)):
                    for stop in range(start+1,len(cf)+1):
                        if not cf[start] or not cf[stop-1]: continue
                        signs.append(([a if not start<=j<stop else -a for j,a in enumerate(cf)],1.2 if start==0 and stop==1 else 1.75))
            else: continue
            for vals,pen in signs:
                try: self.timeline(vals,rate,pen+(.4 if ri is not None and not rates else 0),bool(pen))
                except (ArithmeticError,ValueError,InputError): pass

    def try_structures(self):
        x=self.x
        if len(x)==4 and not any(z.kind=='r' for z in self.p) and min(x)>=0:
            for d,pen in [(x,0),([x[0],x[2],x[1],x[3]],.5)]:
                self.submit(ratio_report(*d).results[:2],'Current and long-term assets, then current and long-term liabilities: '+shortnums(d),pen,1)
        if len(x)==2 and min(x)>0:
            a,b=x
            self.submit([Result('Simple payback',a/b,'n'),Result('Ratio',a/b,'ratio'),Result('Percentage change',(b-a)/a*100,'%'),Result('Change in amount',b-a)],
                        'First value '+fmt(a)+', second value '+fmt(b),.35)
        rates=[j for j,a in enumerate(self.p) if a.kind=='r']
        if len(rates)>1 and len(set(x))!=4: return
        ri=rates or [j for j,a in enumerate(self.p) if not a.kind and 0<a.x<=50]
        for j in ri:
            d=x[:j]+x[j+1:]
            i=x[j]/100
            if not -1<i<=5: continue
            cost=0 if rates else (.2 if j in (0,len(x)-1) else .55)
            # The description may give both replacement intervals before
            # repeating them in the table, or name both lives and zero resale.
            if len(d) in (9,11) and d[0]==2 and min(d[1:3])>100:d=d[1:]
            if len(d)==10 and d[:2]==d[6:8] and min(d[2:4])>max(d[:2]):d=d[2:]
            if len(d) in (10,11,12) and all(isperiod(y) for y in d[:2]):
                j0=3 if d[2]==0 else 2
                if d[:2]==d[j0+2:j0+4] and min(d[j0:j0+2])>max(d[:2]):d=d[j0:]
            if len(d) in (6,7,8,9):
                for row in [True,False]:
                    a,b=(d[::2][:3],d[1::2][:3]) if row else (d[:3],d[3:6])
                    if isperiod(a[1]) and isperiod(b[1]) and a[0]>0 and b[0]>0:
                        L=math.lcm(int(a[1]),int(b[1]))
                        tail=[v for v in d[6:] if v!=L and v!=0]
                        if not tail or (len(tail)<=2 and isperiod(tail[-1])):
                            h=tail[-1] if tail else a[1]
                            self.model(3,dict(i=i,a=a,b=b,h=h,sa=None,sb=None),
                                f'Price, life, annual cost: A {shortnums(a)}  /  B {shortnums(b)}. Rate {_ps(i)}, study {h:g}, LCM {L}.',cost,5)
            if len(d) in (4,8) and i>0:
                for parts in ([ [d] ] if len(d)==4 else [[d[::2],d[1::2]],[d[:4],d[4:]]]):
                    for rev in (0,1):
                        rows=[v[:2]+(v[2:][::-1] if rev else v[2:]) for v in parts]
                        if any(not isperiod(t[3]) for t in rows): continue
                        info=' | '.join(' '.join(map(str,t)) for t in rows)
                        self.model(5,dict(i=i,projects=info),'First cost, annual cost, rework, interval: '+'  /  '.join(shortnums(t) for t in rows)+' at '+_ps(i),cost,len(rows))
            if len(d)==3:
                for k,n in enumerate(d):
                    if not isperiod(n) or n>180: continue
                    u,w=d[:k]+d[k+1:]
                    for p,known in [(w,u),(u,w)]:
                        if p<=0: continue
                        self.model(6,dict(i=i,n=n,p=p,w=known,s=0),
                              f'Known net PW {fmt(known)}, first cost {fmt(p)}, {n:g} years at {_ps(i)}.',cost+.25,2)
            if len(d)==5 and (self.text or self.G>=2):
                for k in (0,2,4):
                    n=d[k]
                    if not isperiod(n): continue
                    z=d[:k]+d[k+1:]
                    if z[2]<=z[0] or min(z)<=0: continue
                    self.model(8,dict(a=z[:2],b=z[2:],n=n,i=i,rows=''),
                               f'A and B cost and benefit pairs {shortnums(z)}. Life {n:g}, MARR {_ps(i)}. Only A and B entered.',cost,2)
        # Remove repeated mentions of a single MARR or horizon in prose.
        if len(x) in (5,6,7) and len(set(x))==4 and not self.text and min(x)>=0:
            vals=list(dict.fromkeys(x))
            if max(vals)>100 and sum(v>100 for v in vals)==2:
                big=[v for v in vals if v>100]
                for rate,n in itertools.permutations([v for v in vals if v<=100]):
                    if not isperiod(n) or rate<=0: continue
                    for w,p in itertools.permutations(big):
                        self.model(6,dict(i=rate/100,n=n,p=p,w=w,s=0),
                            f'Known PW {fmt(w)}, price {fmt(p)}, {n:g} years at {rate:g}%. Repeated numbers counted once.',.7,2,True)

    def try_comparisons(self):
        # Tables are entered across each row. A triangular table has one more
        # entry per new challenger. Values for A and B can be solved directly.
        x=self.x
        if not self.text: return
        for size in range(3,13):
            rows=size*(size+1)//2-3
            if len(x)-rows not in (6,7,8,9,10,11): continue
            front=x[:-rows]
            tail=x[-rows:]
            table=[]
            for k in range(3,size+1):
                table.append(' '.join(str(a) for a in tail[:k]))
                tail=tail[k:]
            for j,z in enumerate(front):
                if self.tagged and self.p[j].kind!="r": continue
                if not 0<z<=100 or self.p[j].kind in ('a','n'): continue
                rest=front[:j]+front[j+1:]
                money=[v for v in rest if v>100]
                if len(money)!=4: continue
                lengths=[v for v in rest if 1<=v<=100 and isperiod(v)]
                if len(lengths)>1 and any(v!=size for v in lengths):
                    lengths=[v for v in lengths if v!=size]
                for n in sorted(set(lengths)):
                    for a,b in [(money[:2],money[2:]),(money[::2],money[1::2])]:
                        if not a[0]<b[0]: continue
                        self.model(8,dict(a=a,b=b,n=n,i=z/100,rows=' | '.join(table)),
                            f'Cost and annual benefit: A {shortnums(a)}, B {shortnums(b)}. Life {n:g}, MARR {z:g}%. Read {size-2} rows starting at C.',.15,3)
        # Three common printed project formats: flat benefits, two blocks, or
        # an arithmetic series. Infer only when the periods agree across rows.
        if not any(isinstance(y,str) and len(y)>=2 for opts,vals in self.groups for y in vals): return
        for j in [len(x)-1,0]:
            if not 0<x[j]<=100: continue
            d=x[:j]+x[j+1:]
            # A project can state both the first and second receipt as
            # well as the fixed increase. Only remove a redundant amount
            # when the amounts, durations and arithmetic all agree.
            if len(d)>12:
                d=compact_ranking(d)
            if len(d)>=2 and d[0]==3 and len(d)>12: d=d[1:]
            if len(d)==12:
                p,a,n,q,b,m,c,h,z,start,g,t=d
                if not (n==m+h==t and all(isperiod(f) and f<=200 for f in (n,m,h))): continue
                for grad,life in [(g,t)]:
                    flows=[[-abs(p)]+[a]*int(n),[-abs(q)]+[b]*int(m)+[c]*int(h),
                           [-abs(z)]+[start+l*grad for l in range(int(life))]]
                    self.model(4,dict(projects=' | '.join(' '.join(map(str,s)) for s in flows),i=x[j]/100,timing='Throughout'),
                      f'A level payments, B two blocks, C increasing by {grad:g}. {n:g} years, {x[j]:g}%. PW high to low and simple payback short to long.',.4,2,True)
            if len(d) in (6,9,12,15,18):
                rows=[d[k:k+3] for k in range(0,len(d),3)]
                if len({s[-1] for s in rows})==1 and isperiod(rows[0][-1]):
                    self.model(4,dict(projects=' | '.join(f'{-abs(p)} {a}x{int(n)}' for p,a,n in rows),i=x[j]/100,timing='Throughout'),
                          f'Each project has a first cost, uniform benefit and life. MARR {x[j]:g}%. PW high to low and payback short to long.',.4,2,True)

    def simple(self):
        p=self.p
        if self.text or len(p)>9: return
        # Monetary values, rates and periods are hypotheses, not mandatory boxes.
        tagged=[j for j,t in enumerate(p) if t.kind=='r']
        rates=tagged or [j for j,t in enumerate(p) if not t.kind and 0<=t.x<=65]
        seen=set()
        for ri in rates:
            rate=p[ri].x/100
            if not -1<rate<=5: continue
            for ni,u in enumerate(p):
                if ni==ri or u.kind in ('r','a') or not isperiod(u.x): continue
                n=int(u.x)
                other=[t for j,t in enumerate(p) if j not in (ri,ni)]
                z=[t.x for t in other if t.kind not in ('n','r')]
                second=[t.x/100 for t in other if t.kind=='r']
                if (tuple(z),n,rate,tuple(second)) in seen: continue
                seen.add((tuple(z),n,rate,tuple(second)))
                prior=(.12 if not tagged else 0)+(.16 if ri not in (0,len(p)-1,len(p)-2) else 0)
                if any(t.kind=='n' for t in other): prior+=.6
                if rate>.35 and not tagged: prior+=.6
                if n>100 and not u.kind: prior+=.5
                info=f'Rate {_ps(rate)}, {n} periods. '
                try: self.terms(z,rate,n,prior,info,second)
                except (ArithmeticError,ValueError,InputError,TypeError): pass
        if len(p)==3 and not tagged:
            for j,u in enumerate(p):
                if not isperiod(u.x) or u.kind in ('r','a'): continue
                n=int(u.x)
                a,b=[v.x for k,v in enumerate(p) if j!=k]
                if a>0 and b>0:
                    for x,y,pen in ((a,b,0),(b,a,.65)):
                        z=Report()
                        z.rate('Interest rate from two amounts',(y/x)**(1/n)-1)
                        z.rate('Declining balance depreciation rate',1-(y/x)**(1/n))
                        z.add('Straight-line annual depreciation',(x-y)/n)
                        if n<=180: z.rate('Uniform IRR',ann_rates(x,y,n)[0] if x>0 and y>0 else None)
                        self.submit(z.results,f'First amount {fmt(x)}, second {fmt(y)}, {n} periods.',pen+.25)
        if len(p)==2:
            for j in rates:
                a=p[1-j].x
                i=p[j].x/100
                if i>0:
                    self.submit([Result('Capitalized value',a/i)],f'Annual amount {fmt(a)} forever at {_ps(i)}.',.12)
                if isperiod(a) and i>=0:
                    self.submit([Result('Effective annual rate',100*math.expm1(a*math.log1p(i/a)),'%'),
                                 Result('Periodic interest rate',100*i/a,'%'),
                                 Result('Nominal annual rate',100*a*math.expm1(math.log1p(i)/a),'%')],
                                 f'Rate {_ps(i)}, {a:g} periods per year.',.1)

    def terms(self,z,i,n,prior,info,second):
        if not z:
            self.submit([Result('Factor '+FLBL[k],f(i,n),'f') for k,f in FUNS.items()],info,prior)
            return
        if len(z)>5: return
        def emit(spec,msg,pen=0):
            a=[]
            for label,fn in spec:
                try: a.append(Result(label,fn(),'',tabval(fn)))
                except (ArithmeticError,ValueError,InputError): continue
            self.submit(a,info+msg,prior+pen)
        for k,x in enumerate(z):
            if not x: continue
            if len(z)<=3:
                emit([('Future value of one amount',lambda:x*FP(i,n)),('Present value of one amount',lambda:x*PF(i,n)),
                      ('Future worth of equal payments',lambda:x*FA(i,n)),('Present worth of equal payments',lambda:x*PA(i,n)),
                      ('Annual payment on a loan',lambda:x*AP(i,n)),('Payment to reach a future target',lambda:x*AF(i,n)),
                      ('Simple interest future value',lambda:x*(1+i*n)),('Declining balance book value',lambda:x*(1-i)**n),
                      ('Declining balance depreciation charge',lambda:x*i*(1-i)**(n-1))],f'Amount {fmt(x)}.',1.25*(len(z)-1+len(second)))
                for g in second:
                    if g<=-1: continue
                    emit([('PW of geometric gradient',lambda:x*PAg(i,g,n)),('Future worth of geometric gradient',lambda:x*PAg(i,g,n)*FP(i,n)),
                          ('Bond price',lambda:x*g*PA(i,n)+x*PF(i,n))],f'First amount or face value {fmt(x)}, second rate {_ps(g)}.')
                freq=next((m for word,m in [('monthly',12),('quarterly',4),('semi',2),('daily',365),('weekly',52)] if word in self.words),None)
                if freq:
                    f=i/freq
                    emit([('Future value with compounding',lambda:x*FP(f,n*freq)),('Present value with compounding',lambda:x*PF(f,n*freq)),
                          ('Loan payment',lambda:x*AP(f,n*freq)),('Present worth of equal payments',lambda:x*PA(f,n*freq)),
                          ('Future worth of equal payments',lambda:x*FA(f,n*freq))],f'Amount {fmt(x)}, {freq} periods/year, {n} years.',0)
        if len(z) in (2,3):
            for k,(p,a) in enumerate(itertools.permutations(z,2)):
                if not p: continue
                pen=1.25*(len(z)-2)+(.55 if k else 0)
                emit([('PW of project',lambda:-abs(p)+a*PA(i,n)),('Annual worth of project',lambda:a-abs(p)*AP(i,n)),
                      ('Annual capital recovery',lambda:p*AP(i,n)-a*AF(i,n)),('Present value of savings and resale',lambda:p*PA(i,n)+a*PF(i,n)),
                      ('Annual cost',lambda:abs(p)*AP(i,n)+a),
                      ('PW of arithmetic gradient',lambda:(p+a*AG(i,n))*PA(i,n)),
                      ('Future worth of arithmetic gradient',lambda:(p+a*AG(i,n))*FA(i,n)),
                      ('Annual worth of arithmetic gradient',lambda:p+a*AG(i,n)),
                      ('PW of decreasing gradient',lambda:(p-a*AG(i,n))*PA(i,n))],
                       f'Amounts {fmt(p)} and {fmt(a)} in that order.',pen)
                if len(z)==2 and a>0 and p>0 and n<=180:
                    rs=ann_rates(p,a,n)
                    if rs: self.submit([Result('Uniform IRR',100*rs[0],'%'),Result('Simple payback',p/a,'n')],f'Price {fmt(p)}, annual savings {fmt(a)}, {n} years. MARR does not enter either formula.',prior+pen+.15)
        if len(z)==3:
            for k,(p,a,s) in enumerate(itertools.permutations(z)):
                if not p: continue
                pen=.5 if k else 0
                if p<0: p=abs(p)
                if p<max(a,s): pen+=.4
                emit([('Project PW',lambda:-p+a*PA(i,n)+s*PF(i,n)),('Project annual worth',lambda:-p*AP(i,n)+a+s*AF(i,n)),
                      ('Project future worth',lambda:-p*FP(i,n)+a*FA(i,n)+s),
                      ('PW of costs',lambda:p+a*PA(i,n)-s*PF(i,n)),('Annual cost',lambda:p*AP(i,n)+a-s*AF(i,n))],
                      f'Price {fmt(p)}, annual {fmt(a)}, resale {fmt(s)}.',pen)
                emit([('PW after expenses',lambda:-p+(a-s)*PA(i,n)),('Annual worth after expenses',lambda:a-s-p*AP(i,n))],
                       f'Price {fmt(p)}, annual benefit {fmt(a)}, annual expense {fmt(s)}.',pen)
                if i>0:
                    emit([('Infinite PW with rework',lambda:p+a/i+s*AF(i,n)/i)],f'First {fmt(p)}, annual {fmt(a)}, rework {fmt(s)} every {n} periods.',pen)
                if n<=180 and p>0 and a>0 and s>=0 and p>=max(a,s):
                    roots=ann_rates(p,a,n,s)
                    if roots: self.submit([Result('IRR with salvage',roots[0]*100,'%')],f'Price {fmt(p)}, annual {fmt(a)}, resale {fmt(s)}, life {n}.',prior+pen+.1)


    def more_models(self):
        x=self.x
        n=len(x)
        if self.text or n<2: return
        # Common depreciation and accounting layouts.
        if n==4:
            for a,b,c,d in [x,[x[0],x[2],x[1],x[3]]]:
                if a>b>=0 and isperiod(c) and d==int(d) and 0<=d<=c:
                    z=Report()
                    z.add('Straight-line book value',a-(a-b)*d/c)
                    z.add('Accumulated depreciation',(a-b)*d/c)
                    z.add('Annual depreciation',(a-b)/c)
                    z.rate('Declining balance rate for same book value',1-(1-(a-b)*d/(a*c))**(1/d) if d else None)
                    self.submit(z.results,f'Price {fmt(a)}, salvage {fmt(b)}, life {c:g}, elapsed years {d:g}.',.14,24)
            for a,b,u,v in [x,[x[0],x[2],x[1],x[3]]]:
                if min(a,b)>0 and max(u,v)<=100 and min(u,v)>=0 and min(a,b)>max(u,v):
                    self.model(14,dict(cap=[a,b],rates=[u/100,v/100]),f'Capital {fmt(a)} at {u:g}% and {fmt(b)} at {v:g}%.',.35,1)
        if n in (6,7,8) and min(x)>=0 and not any(z.kind=='r' for z in self.p):
            ca,la,cl,ll,inv,pre,*other=x
            if ca>=inv+pre and ca+la>=cl+ll:
                r=ratio_report(ca,la,cl,ll,inv,pre,*(other+[None,None])[:2])
                self.submit(r.results,'Assets first, then liabilities. Inventory and prepaids follow. Sales and net income come last.',.35,1,True)
        if len(x)==5 and x[0]>100 and x[1]>=0 and all(0<=v<=100 for v in x[2:4]) and isperiod(x[4]) and x[0]>=x[1]:
            self.model(21,dict(m=x[0],k=x[1],p=x[2]/100,q=x[3]/100,n=x[4]),'Market, prior adopters, innovation %, imitation %, number of periods.',.32,3)
        if len(x) in (6,7) and x[0]>100 and all(0<=v<=100 for v in x[1:5]):
            self.model(22,dict(m=x[0],f=[v/100 for v in x[1:5]],n=x[5] if len(x)==7 else 1,margin=x[-1]),'Market, four ATAR percentages, units per repeater (default 1), margin.',.35)
        if n in (4,5,6) and all(0<=v<=100 for v in x) and x[0]+x[1]<=100:
            self.model(20,dict(shares=[v/100 for v in x[:2]],conv=[v/100 for v in x[2:4]],aware=x[4]/100 if n>4 else 1,avail=x[5]/100 if n>5 else 1,m=None),
                       'Two survey shares, two conversion percentages, then awareness and availability.',.55)
        if n==7:
            mu,sd,cp,cf,start,end,step=x
            if 0<sd<mu and 0<cp<cf and 0<start<end and step>0 and (end-start)/step<200:
                self.model(19,dict(model='Block cost',cost=[cp,cf],t=[start+step*l for l in range(1+int((end-start)/step))],mt=[],normal=[mu,sd]),
                         'Normal lifetime mean and spread, preventive and failure costs, first interval, last interval, step. Lecture CDF approximation.',.15)
        if 6<=n<=42 and x[0]>100 and 0<x[1]<100 and 0<x[2]<=50 and max(x[3:])<=x[0] and min(x[3:])>=0:
            for d,i in (x[1:3],x[2:0:-1]):
                self.model(18,dict(i=i/100,a=[x[0],0,d],om=' '.join(map(str,x[3:])),sa=[],b=[],omb='',sb=[]),
                        f'Price {fmt(x[0])}, depreciation {d:g}%, interest {i:g}%, rest are annual repair costs. No installation.',.45,2,True)
        # A loan, price, term and frequency can occur in any order.
        if n==4:
            for ri,ni,mi,pi in itertools.permutations(range(4)):
                if self.p[ri].kind not in ('','r') or self.p[pi].kind in ('n','r') or self.p[ni].kind in ('r','a') or self.p[mi].kind: continue
                a,i,k,m=x[pi],x[ri]/100,x[ni],x[mi]
                if not (0<i<=.6 and m in MSET and isperiod(k) and k<=100 and a>max(k,i*100)): continue
                rate=i/m
                try:
                    r=Report()
                    r.add('Monthly or periodic loan payment',a*AP(rate,m*k))
                    r.add('Future value with nominal interest',a*FP(rate,m*k))
                    r.add('Present value with nominal interest',a*PF(rate,m*k))
                    r.add('Future worth of equal payments',a*FA(rate,m*k))
                    r.add('Present worth of equal payments',a*PA(rate,m*k))
                    self.submit(r.results,f'Amount {fmt(a)}, nominal {_ps(i)}, {m:g} periods per year for {k:g} years.',.18)
                except ArithmeticError: pass
        if n in (4,5) and min(x)>0:
            for a,b,rate,k in (x[:4],[x[0],x[2],x[1],x[3]]):
                if max(a,b)<=100 or not isperiod(k) or rate>50 or min(a,b)<=50: continue
                m=x[4] if n==5 and x[4] in MSET else 2 if 'semi' in self.words else 4 if 'quarter' in self.words else 1
                if k*m>600: continue
                try:
                    rs=ann_rates(b,a*rate/100/m,int(k*m),a)
                    if len(rs)==1:
                        y=rs[0]
                        self.submit([Result('Periodic bond yield',y*100,'%'),Result('Effective annual bond yield',((1+y)**m-1)*100,'%')],
                          f'Face {fmt(a)}, price {fmt(b)}, coupon {rate:g}%, term {k:g}, {m:g} coupons per year.',.45)
                except (ValueError,ArithmeticError,InputError): pass

    def deeper(self):
        if self.G!=1 or self.text or len(self.p)>7 or any(a.kind=='r' and a.x>200 for a in self.p): return
        # Use the original broad formula library only for plausible partitions.
        # This keeps the common route quick and bounds the combinatorial search.
        sets=[]
        tagged=[j for j,t in enumerate(self.p) if t.kind=='r']
        for ids in ([tagged] if tagged else [[j] for j,t in enumerate(self.p) if t.kind=='' and 0<t.x<=40]+[[]]):
            rs=[self.x[j] for j in ids]
            if len(rs)>3: continue
            am=[t.x for j,t in enumerate(self.p) if j not in ids and (t.kind=='a' or (t.kind!='n' and (not isperiod(t.x) or t.x>80)))]
            ns=[t.x for j,t in enumerate(self.p) if j not in ids and (t.kind=='n' or (not t.kind and isperiod(t.x) and t.x<=80))]
            if not am and ns and len(ns)>1: am.append(ns.pop(0))
            if len(ns)<=4 and len(am)<=4 and (am or rs): sets.append((am,ns,rs))
        for am,ns,rs in sets[:4]:
            try:
                v=dict(filter='Any formula',am=am,ns=ns,rates=[a/100 for a in rs],split='As entered')
                result=broad(v,' '.join(self.groups[0][0]))
                m=result.matches[0]
                if self.clue and not self.clue.search(m.why): continue
                if len(m.indexes)==1:
                    self.keep(Hyp(2.65,(Hit(0,m.indexes[0],'Extended formula search',m.why,0),),
                              'Assumed amounts '+shortnums(am)+' • periods '+shortnums(ns)+' • rates (%) '+shortnums(rs),0,True))
                elif m.status=='CHECK' and result.extra: self.hints=result.extra[:6]
            except (ArithmeticError,InputError,ValueError,TypeError): continue
            finally: TBL[0],MISS[0]=False,False

    def output(self):
        r=Report()
        r.matches=[]
        r.chips=[]
        if not self.top:
            r.matches=[Match('NO MATCH','Check what I read','Check that you kept the % signs and copied the choices in order. If the question lists money for each year, use a minus sign for money you pay and enter 0 for any year when nothing changes hands.')]
            r.extra=[('head','NUMBERS READ'),('body',shortnums(self.x))]
            if self.clue: r.extra.append(('body','Try clearing the optional words to widen the search.'))
            if self.G>1: r.extra.append(('body','I could not explain every group together. Try one part at a time.'))
            if self.text: r.extra.append(('body','For rankings, open “Rank PW & payback”. For an IRR table, open “Incremental IRR”.'))
            if self.hints: r.extra.extend(self.hints)
            r.extra.append(('muted','For more control open Calculators and choose Advanced Calculator to separate amounts, rates and periods.'))
            return r
        order=sorted(self.top.values(),key=lambda h:h.score)
        best=order[0]
        rivals=[h for h in order[1:] if h.score-best.score<.52 and not (len(best.hits)>1 and self.G==1 and set(z.index for z in h.hits)<set(z.index for z in best.hits))]
        r.jump=best.jump
        def selection(hit):
            word=self.groups[hit.key][0][hit.index]
            if hit.title=='Selected project': word='Project '+word
            if hit.title=='Lower cost alternative':word='First column (A)' if word.upper()=='A' else 'Second column (B)'
            if '%' in hit.shown and '%' not in word and hit.shown.endswith('%'): word+='%'
            return f'{LET[hit.index]}  →  {word}'
        for hit in best.hits:
            different=next((v for alt in rivals for v in alt.hits if v.key==hit.key and v.index!=hit.index),None)
            prefix=f'Part {hit.key+1}   •   ' if self.G>1 else ''
            if different:
                why=hit.title+' gives '+selection(hit)+'. '+different.title+' gives '+selection(different)+'.'
                if hit.title==different.title: why+=' Different assumptions fit. Check the rate, payment timing or rounding.'
                else: why+=' Use the words after “find” or “calculate” to narrow this down.'
                r.matches.append(Match('CHECK',prefix+'Two interpretations fit',why))
                for row in (hit,different):
                    name=clue_for(row.title)[1]
                    if name and name not in r.chips: r.chips.append(name)
            else:
                check=best.risky or hit.error>.001 or best.score>1.8
                r.matches.append(Match('CHECK' if check else 'BEST FIT',prefix+'Choice '+selection(hit),hit.title+'   •   '+hit.shown,(hit.index,)))
        if self.G==1 and len(best.hits)>1 and all(hit.title=='IRR' for hit in best.hits) and all(m.indexes for m in r.matches):
            r.root_note=f'{len(best.hits)} IRRs fit the same cash flows. Select all shown only if the question asks for all of them.'
        r.extra.extend([('head','HOW I READ THE QUESTION'),('body',best.setup)])
        if best.risky: r.extra.append(('warn','I inferred a missing detail. Confirm the setup above.'))
        if self.G>1: r.extra.append(('muted','Letters start at A within each group. Check the result names against the order of your question.'))
        if self.clue and self.G==1: r.extra.append(('muted','Narrowed by the words “'+self.clue_name+'”. Clear that field to try other formulas.'))
        if not rivals: r.extra.append(('muted','This is a numerical fit. Check that the label answers what the question asks.'))
        return r


# Main Calculator. Scores compare conventions and fit, not probabilities.
# These models depend on the inputs and options only, never on examples or an answer key.
FREQUENCIES={1:'annual',2:'semiannual',4:'quarterly',12:'monthly',52:'weekly',365:'daily',0:'continuous'}
def freq_words(s):
    return [m for _,m in sorted((z.start(),m) for regex,m in [
        (r'semi[ -]?annual|twice a year|half.year',2),(r'quarter|every 3 months',4),
        (r'monthly|per month|each month',12),(r'weekly|per week',52),
        (r'daily|each day',365),(r'continuous',0),(r'compounded annually|annual compounding|annually compounded|^annually\b',1)]
        for z in re.finditer(regex,s))]
def effective(i,m):
    return math.expm1(m*math.log1p(i/m) if m else i)

AIMS=[
 (r'remaining balance|outstanding|unpaid|payoff balance|^monthly balance$|^balance$','remaining balance','Remaining balance'),
 (r'equal deposits','equal deposits','Equal deposits'),
 (r'odd.*even|even.*odd','odd year','Odd and even years'),
 (r'minimum revenue|final revenue','final revenue','Final revenue'),
 (r'withdraw','withdrawal','Withdrawal'),
 (r'last payment|final payment|smaller payment','Last payment','Last payment'),
 (r'how many payments|payment count|loan term|pay off|paid off','Payment count|Payoff time','Payment count'),
 (r'principal (?:part|portion|payment)|principal paid|^principal$','Principal paid','Principal paid'),
 (r'simple interest','Simple interest','Simple interest'),
 (r'interest (?:paid|charge|earned|part)|^interest$','interest (?:paid|charge|earned|on payment)','Interest charge'),
 (r'declining balance value','book value|scrap value','Book value'),
 (r'depreciation rate|same book value','declining balance rate|depreciation rate','Depreciation rate'),
 (r'accumulated depreciation','accumulated depreciation','Accumulated depreciation'),
 (r'book value|scrap value','book value|scrap value','Book value'),
 (r'depreciation (?:expense|charge)|charge in|annual depreciation','charge|annual depreciation','Depreciation charge'),
 (r'precise|exact err','precise ERR','Precise ERR'),(r'approx', 'approximate ERR','Approximate ERR'),
 (r'annual (?:irr|yield)|effective annual yield','effective annual bond yield|annual irr','Annual IRR'),
 (r'per.period yield|periodic yield','periodic bond yield','Periodic yield'),
 (r'coupon|bond price','bond price','Bond price'),
 (r'first deposit|first payment amount','first deposit','First deposit'),
 (r'annual toll|collect.*each year','toll','Annual toll'),
 (r'capital recovery|annual capital cost','recovery|annual payment on a loan','Capital recovery'),
 (r'set aside|sinking fund|deposit|save each|save per','deposit|reach a future','Sinking fund'),
 (r'(?:monthly|annual|periodic|loan) payment|installment|instalment|borrow','payment on a loan|loan payment','Loan payment'),
 (r'income tax|taxes','income tax','Income tax'),
 (r'\bebitda\b',r'\bebitda\b','EBITDA'),(r'\bebit\b',r'\bebit\b','EBIT'),
 (r'total assets','total assets','Total assets'),
 (r'long.term debt','long.term debt','Long-term debt'),
 (r'net income|after.tax income','net income','Net income'),
 (r'purchase intention|potential share','potential share','Potential share'),
 (r'forecast share|market share','forecast share','Forecast share'),
 (r'profit','profit','Profit'),(r'units sold','units sold','Units sold'),
 (r'new adopters|new buyers','new in last','New adopters'),
 (r'cumulative adopters','cumulative adopters','Cumulative adopters'),
 (r'weighted cost|cost of capital|wacc','wacc','WACC'),
 (r'optima.*(?:interval|replacement)|replacement interval','Best interval','Replacement interval'),
 (r'economic life','Economic life','Economic life'),
 (r'(?:percent|percentage|%) (?:change|increase|decrease)|horizontal','percentage change','Percentage change'),
 (r'current ratio|quick|acid.test|equity ratio|turnover|return on (?:assets|equity)|\bro[ae]\b','ratio|turnover|return on|share of total','Financial ratio'),
 (r'change in amount|dollar change','change in amount','Change in amount'),
 (r'interest rate$|rate of return$',r'interest rate|irr|yield|effective annual rate','Interest rate'),
 (r'how long|periods$','periods needed|payment count|payoff|payback','Periods'),
 (r'present cost|maximum price|worth today|invest today|deposit now|net present|present amount|value today','present|price|pw|capitalized','Present worth'),
 (r'worth at the end|accumulated|balance at','future|accumulated value','Future worth'),
 (r'selected project|winner','selected project|winner','Selected project')]
OLD_CLUES=CLUES
CLUES=AIMS+OLD_CLUES

def target_clue(s):
    s=s.lower().strip()
    if 'book value' in s and ('charge' in s or 'expense' in s):
        return re.compile('book value|depreciation charge',re.I),'Book value and depreciation'
    if 'principal' in s and 'interest' in s:return re.compile('Principal paid|Interest on payment',re.I),'Principal and interest'
    if ('future' in s or 'present' in s) and len(set(freq_words(s)))==2:
        return re.compile(('Future' if 'future' in s else 'Present')+' worth of equal payments',re.I),'Equal payments'
    if 'discounted payback' in s:return re.compile('discounted payback|payoff time',re.I),'Discounted payback'
    if 'nominal' in s and 'effective' not in s:return re.compile('nominal annual rate',re.I),'Nominal rate'
    if 'payoff time' in s or 'fractional' in s:return re.compile('payoff time',re.I),'Payoff time'
    if 'simple interest' in s:return clue_for('simple interest')
    if 'annual worth' in s or 'annual cost' in s:
        return re.compile(r'annual (?:net )?(?:worth|cost)|recovery|\baw\b',re.I),'Annual worth'
    if 'effective' in s and not any(w in s for w in ('irr','yield','return on')):
        return re.compile('effective annual rate',re.I),'Effective rate'
    if 'deposit now' in s or 'deposit today' in s: return clue_for('present')
    if 'incremental' in s: return re.compile('increment|crossover',re.I),'Incremental IRR'
    if 'interest rate' in s and any(k in s for k in ('present','future','payback')): return clue_for(s.replace('interest rate',''))
    if 'internal rate of return' in s: return clue_for('irr')
    if 'external rate of return' in s: return clue_for('err')
    return clue_for(s)

class MainCalculator(Search):
    def __init__(self,given,choices,words):
        super().__init__(given,choices,words)
        self.tagged=[j for j,a in enumerate(self.p) if a.kind=='r']
        self.freq=freq_words(self.words)
        self.due=bool(re.search(r'\bdue\b|beginning|in advance|starting (?:today|now)|first (?:payment|deposit|one|coupon) (?:is |at )?(?:today|now|immediately|t ?= ?0)',self.words))
        self.end=bool(re.search(r'ordinary|end of (each|every)|first payment in one',self.words))
        tail=re.split(r'\b(?:find|calculate|determine|identify|what is|how much)\b',given,flags=re.I)
        self.request=words.strip() or (tail[-1] if len(tail)>1 else '')
        self.clue,self.clue_name=target_clue(self.request)
        self.answer_pct=all('%' in w for w in self.groups[0][0] if w!='?')
        self.period_hint=bool(re.search(r'\bmonths?\b',self.words))
        self.multi=False
        self.batches={}
        self.roots=[]
        self.ignore_legacy_freq=bool(self.freq and len(self.p)==3 and self.G==1)

    def keep(self,h):
        # Discard unusable proposals before comparing the remaining letters.
        if not h.hits or not math.isfinite(h.score): return
        if h.score>7: return
        if (not self.tagged and len(self.x)>=4 and 0<self.x[-1]<=50 and
            max(self.x[:-1])>100*self.x[-1] and min(self.x)<0 and h.hits[0].title=='IRR'
            and 'MARR' not in h.setup and not self.clue):
            h=Hyp(h.score+1.36,h.hits,h.setup,h.jump,True)
        super().keep(h)

    def submit(self,results,setup,prior=0,jump=None,risk=False):
        if not results:return
        if jump==5 and len(results)==2 and self.text and all(z.name.startswith('Infinite PW cost') for z in results):
            # If the last choices are the alternatives themselves, compare
            # their costs too. A means first column, B means second column.
            a,b=[z.x for z in results]
            if any(v in ('A','B') for opts,vals in self.groups for v in vals) and not math.isclose(a,b):
                results=results+[Result('Lower cost alternative',winner(a,b))]
                setup+=' The last choice is the cheaper road. A is the first column, B the second.'
        self.combined(results,setup,prior,jump,risk)
        if self.G>1:
            return super().submit(results,setup,prior,jump,risk)
        for z in results:
            if isinstance(z.x,list) or z.x is None:continue
            name=z.name.lower()
            if self.clue and not self.clue.search(name):continue
            if 'straight' in self.words and 'declining' in name: continue
            if 'declining' in self.words and 'straight' in name: continue
            if z.unit=='%' and not self.answer_pct and abs(z.x)>200 and not self.clue: continue
            if self.tagged and name in ('ratio','simple payback','percentage change','change in amount') and len(self.x)==2: continue
            if self.tagged and (name.startswith('straight-line') or name in ('annual depreciation','accumulated depreciation')) and 'straight' not in self.words: continue
            if self.ignore_legacy_freq and name in ('future value with compounding','present value with compounding','loan payment'):continue
            pen=prior
            if ' 1 years.' in setup and 'payments' in name and not self.due:pen+=1.3
            if ' 1 years.' in setup and name=='interest earned' and not self.clue:pen+=.35
            if ' 1 periods.' in setup and ('of equal payments' in name or 'reach a future' in name):pen+=1.65
            if ' 1 periods.' in setup and 'declining balance' in name and 'deprec' not in self.words:pen+=.6
            if 'compound' in self.request.lower() and 'future' in self.request.lower() and name=='interest earned': continue
            if name.startswith('simple interest') and 'simple' not in self.words:
                pen+=.42 if len(self.x)==3 and (max(self.x)<=100 or min(self.x)==1) and 'compound' not in self.words else .78
            if self.request and 'compound' in self.request.lower() and name.startswith('simple interest'):continue
            if 'geometric' in self.words and 'arithmetic' in name: continue
            if 'arithmetic' in self.words and 'geometric' in name: continue
            if self.due and name=='bond price' and 'First coupon now.' not in setup: continue
            if self.due and name in ('payment to reach a future target','annual payment on a loan'):continue
            if name=='pw of project' and 'Amounts ' in setup:
                if abs(self.x[0])<100 and max(self.x)>1000:pen+=.58
            if name=='present value of savings and resale' and not self.tagged and max(self.x)>1000 and sum(v>100 for v in self.x)==1:pen+=.92
            if 'declining balance' in name and not self.clue and self.tagged and len(self.x)==3 and max(self.x)>100 and any(j.x>40 and isperiod(j.x) and j.x<100 for j in self.p if j.kind!='r'):pen+=.45
            if name.startswith('infinite pw') and self.x and self.x[0]>0 and max(self.x)>1000*self.x[0] and not self.clue:pen+=1.0
            if len(self.tagged)>=2 and name in ('effective annual rate','future value of one amount','present value of one amount','payment to reach a future target') and setup.startswith('Rate '):pen+=.9
            if name.startswith('periodic') and self.period_hint and self.freq: pen-=.45
            if name.startswith('payment to reach'):pen+=.17
            if name=='simple payback' and len(self.x)>2 and self.tagged and not self.clue:pen+=.6
            if 'ratio' in name and len(self.x)>4 and not self.clue:pen+=.55
            if self.due and 'equal payments' in name and 'begin' not in name:continue
            if self.freq and setup.startswith('Rate ') and 'periods. Amount ' in setup and self.tagged:
                if any(x in name for x in ('future','present','payment','interest')):pen+=1.9
            if re.search(r'\b(?:first|left) column\b',self.request.lower()) and re.search(r'\bb\b',name):continue
            if re.search(r'\b(?:second|right) column\b',self.request.lower()) and re.search(r'\ba\b',name):continue
            if self.request and re.search(r'\b(?:a|b)\b$',self.request.lower()) and re.search(r'\b[ab]\b',name):
                if not re.search(r'\b'+self.request.lower()[-1]+r'\b',name): continue
            if 'irr' in name and 'err' in self.request.lower(): continue
            if (name.startswith('precise err') or name.startswith('approximate err')) and not self.clue and 'marr' not in self.words and not self.tagged:
                pen+=.35
            if self.clue and pen>0: pen*=.88
            if not isinstance(z.x,str) and not math.isfinite(z.x): continue
            super().submit([z],setup,pen,jump,risk or pen>=1.05)

    def put(self,name,value,setup,prior=0,jump=None,unit='',risk=False):
        self.submit([Result(name,value,unit)],setup,prior,jump,risk)

    def roles(self,limit=60):
        for j,z in enumerate(self.p):
            if self.tagged and j not in self.tagged:continue
            if z.kind in ('a','n') or not 0<z.x<=limit:continue
            yield z.x/100,self.x[:j]+self.x[j+1:],0 if self.tagged else (.18 if j in (0,len(self.x)-1) else .35)

    def inventory(self):
        x=self.x
        if self.text:return
        if len(x)==2 and min(x)>0:
            a,b=x
            if not self.tagged:
                msg=f'First value {fmt(a)} divided by {fmt(b)}.'
                self.put('Ratio / share of total',a/b,msg,.06,1,'ratio')
                if (self.answer_pct and a!=b) or self.clue_name=='Percentage change':
                    self.put('Percentage change',100*(b-a)/a,f'Old {fmt(a)}, new {fmt(b)}.',-.57 if 1<b/a<2 else .1,17,'%')
                self.put('Inventory turnover',a/b,msg,.3,1)
                
        if len(x)==4 and min(x)>=0:
            a,b,c,d=x
            if not self.tagged:
                for horizon,price,elapsed,observed in (x,[x[3],x[0],x[1],x[2]]):
                    if isperiod(horizon) and isperiod(elapsed) and horizon>elapsed and price>observed>horizon:
                        factor=(observed/price)**(1/elapsed)
                        self.put('Declining balance book value',price*factor**horizon,
                              f'Cost {fmt(price)}, value {fmt(observed)} after {elapsed:g} years. Implied depreciation {_ps(1-factor)}. Estimate for year {horizon:g}.',-.58,24)
            if a>=b+c and d>0 and not self.tagged and (a/d<200 or self.clue):
                self.put('Quick ratio',(a-b-c)/d,'Current assets less prepaids and inventory, divided by current liabilities.',-.48,1,'ratio')
                self.put('Current ratio',a/d,'First amount is current assets and last is current debt.',.62,1,'ratio',True)
            if not self.tagged:
                for p,s,n,t in (x, (x[0],x[2],x[1],x[3]), (x[3],x[2],x[1],x[0]),(x[1],x[3],x[2],x[0])):
                    if p>s>=0 and p>n and isperiod(n) and isperiod(t) and t<=n:
                        ch=(p-s)/n
                        info=f'Straight line. Cost {fmt(p)}, salvage {fmt(s)}, life {int(n)}, year {int(t)}.'
                        self.put('Straight-line book value',p-t*ch,info,-.47,24)
                        self.put('Accumulated depreciation',t*ch,info,-.25,24)
                        self.put('Annual depreciation',ch,info,-.20,24)
        if len(x)==3 and not self.tagged:
            a,b,c=x
            if a>b>c>0 and a>100:
                self.put('Quick ratio',(a-b)/c,'Current assets less inventory, divided by current debt.',.45,1,'ratio')
        if 4<=len(x)<=10 and 0<x[-1]<=65 and x[0]>100 and x[0]>x[1]>0 and min(x[2:-1])>=0:
            if self.tagged==[len(x)-1] or not self.tagged:
                vals=x[2:-1]
                self.model(16,dict(sales=x[0],cogs=x[1],ex=vals,taxmode='Rate (%)',tax=x[-1],div=None,re=None),
                    'Sales, cost of goods, expenses, then income tax rate. Expenses total '+fmt(sum(vals))+'.',.23 if self.tagged else .8)
        if len(x)==4 and x[0]>100 and x[0]>x[1]>=0 and all(0<v<=100 for v in x[2:]):
            self.model(21,dict(m=x[0],k=x[1],p=x[2]/100,q=x[3]/100,n=1),
                       'Bass model. Market, prior adopters, p and q. Forecast one period.',.15)
        if 4<=len(x)<=12 and len(x)%2==0 and min(x)>=0 and max(x)<=100:
            for y,z in ((x[::2],x[1::2]),(x[1::2],x[::2])):
                if 99.95<=sum(y)<=100.05:
                    self.put('Potential share',sum(k*l for k,l in zip(y,z))/100,'Multiply each survey share by its conversion rate, then add.',-.35,20,'%')
        if len(x)==5 and x[0]>100 and all(0<=v<=100 for v in x[1:]):
            self.put('ATAR repeat buyers',x[0]*math.prod(x[1:])/1e8,'Population times awareness, trial, availability and repeat.',.3,22)
        if len(x) in (6,7) and x[0]>100 and all(0<=v<=100 for v in x[1:5]):
            mult=math.prod(x[1:5])/1e8
            units=x[0]*mult*(1 if len(x)==6 else x[5])
            self.submit([Result('Units sold',units),Result('ATAR profit',units*x[-1])],
                         f'Expected units {fmt(units)}, margin {fmt(x[-1])} per unit.',-.15,22)
        if len(x)==5 and all(0<=v<=100 for v in x) and x[0]+x[1]<=100:
            self.put('Forecast share',(x[0]*x[2]+x[1]*x[3])*x[4]/10000,'Intentions times conversion, adjusted for joint reach.',-.48,20,'%')
        if len(x) in (6,8,10) and all(a>0 for a in x) and max(x)>100:
            for w,c in [(x[::2],x[1::2]),(x[:len(x)//2],x[len(x)//2:])]:
                if min(w)>100 and max(c)<=100:
                    self.model(14,dict(cap=w,rates=[j/100 for j in c]),'Capital invested and matching financing rates.',.15,1)

    def time_models(self):
        if self.text or len(self.p)>8:return
        x=self.x
        if len(x)>1 and min(x)<0:return
        for i,d,pen in self.roles(100):
            if not d or (len(d)<=2 and self.answer_pct and self.tagged and any(isperiod(v) and v<=100 for v in d)):
                if d and max(d)<=100 and len(d)==2 and self.tagged and len(self.tagged)>1:continue
                for m in (self.freq or [1,2,4,12,52,365,0]):
                    r=effective(i,m)
                    self.put('Effective annual rate',100*r,f'Nominal {_ps(i)}, {FREQUENCIES[m]} compounding.',pen+(.25 if not self.freq else -.5)+(.85 if m==1 and not self.freq else 0),38,'%',not self.freq)
            if len(d)!=2 or len(self.tagged)>1:continue
            a,b=d
            if min(d)>0 and (max(d)>100 or (self.clue and self.clue_name=='Periods')):
                t=math.log(b/a)/math.log1p(i)
                if 0<t<=1200:
                    if t>1 and t<600 and abs(t-round(t))<.22:
                        self.put('Periods needed',round(t),f'Grow {fmt(a)} to {fmt(b)} at {_ps(i)}. {t:.4f} periods rounded to whole periods.',pen+.59,26,'n',True)
                    self.put('Periods needed',t,f'Grow {fmt(a)} to {fmt(b)} at {_ps(i)} per period.',pen,26,'n')
            for n,v in (d,d[::-1]):
                if not isperiod(n) or v<=0 or v<n or n>600:continue
                if v<100 and not self.tagged:continue
                n=int(n)
                base=f'{fmt(v)} at {_ps(i)}'
                if n<=12:
                    self.put('Simple interest for months',v*(1+i*n/12),f'{base} per year for {n} months, simple interest.',pen+(.12 if 'simple' in self.words else .37),27,'',not self.period_hint)
                for m in (self.freq or [1,2,4,12,52,365,0]):
                    if not self.freq and i>0.5:continue
                    fr=FREQUENCIES[m]
                    r=effective(i,m)
                    assumed=m!=1 and not self.freq
                    cost=pen+(-.75 if self.freq else (.12 if m==1 else .31 if m in (12,4) else .43))
                    msg=f'{base} nominal, {fr} compounding, {n} years.'
                    if n*math.log1p(r)<560:
                        if m!=1 or self.freq:
                            self.submit([Result('Future value of one amount',v*FP(r,n)),Result('Present value of one amount',v*PF(r,n)),
                                 Result('Interest earned',v*(FP(r,n)-1))],msg,cost,59,assumed)
                        if self.due or not self.end:
                            self.submit([Result('Present worth of equal payments beginning now',v*PA(r,n)*(1+r)),
                                     Result('Future worth of equal payments beginning now',v*FA(r,n)*(1+r))],
                                msg+' Annual payments start today.',cost+(-.42 if self.due else .13),29,not self.due or assumed)
                        if (m!=1 or self.freq) and not self.due:
                            self.submit([Result('Present worth of annual payments',v*PA(r,n)),Result('Future worth of annual payments',v*FA(r,n)),
                                         Result('Annual payment on a loan',v*AP(r,n)),Result('Annual deposit to reach a future target',v*AF(r,n))],
                                    msg+' Payments at year-end.',cost+.15,28,assumed)
                    if m not in (2,4,12,52,365):continue
                    if m in (52,365) and not self.freq:continue
                    rt=i/m
                    for count,unit in ((n,'payments'),(n*m,'years')):
                        if count>3600 or count*math.log1p(rt)>500:continue
                        if unit=='years' and self.period_hint:continue
                        sc=cost+(.04 if m==12 and count%12==0 else .24)
                        if unit=='years' and m==12 and n>=36 and n%12==0 and self.freq and 'year' not in self.words:
                            sc+=.85
                        desc=f'{base} nominal. {count} {fr} payments at {_ps(rt)} per payment.'
                        if not self.due:
                            self.submit([Result('Periodic loan payment',v*AP(rt,count)),Result('Present worth of equal payments',v*PA(rt,count)),
                                     Result('Future worth of equal payments',v*FA(rt,count)),Result('Periodic deposit to reach a future target',v*AF(rt,count))],
                                      desc+' First payment in one period.',sc,28,assumed)
                        if not self.end:
                            self.submit([Result('Present worth of equal payments beginning now',v*PA(rt,count)*(1+rt)),
                                       Result('Loan payment beginning now',v*AP(rt,count)/(1+rt))],
                                     desc+' First payment now.',sc+(-.24 if self.due else .15),29,not self.due or assumed)
                        if count==n:
                            self.submit([Result('Interest charge',v*(FP(rt,count)-1)),Result('Future value',v*FP(rt,count)),
                                         Result('Present value',v*PF(rt,count))],desc.replace('payments','periods'),sc+.18,59,assumed)
                if not self.freq and not self.due and (n>1 and n<=50):
                    # Annuity amounts repeated at a different frequency from compounding.
                    for k,m in ((4,12),(2,12),(12,2)):
                        rt=math.expm1(math.log1p(i/m)*m/k)
                        self.submit([Result('Future worth of equal payments',v*FA(rt,n*k)),Result('Present worth of equal payments',v*PA(rt,n*k))],
                            f'{n*k} {FREQUENCIES[k]} payments of {fmt(v)}, {FREQUENCIES[m]} compounding at {_ps(i)}.',pen+.74,40,True)
        if 2<=len(self.tagged)<=5:
            amounts=[t.x for t in self.p if t.kind!='r' and t.x>100]
            ns=[t.x for t in self.p if t.kind!='r' and isperiod(t.x) and t.x<=100]
            rates=[x[j]/100 for j in self.tagged]
            if len(amounts)==2 and 365 in amounts and len(rates)>1:
                amounts.remove(365)
            if len(amounts)==1 and len(ns)==1 and len(rates)==2 and min(rates)>0 and max(rates)<1:
                g,i=rates
                n=ns[0]
                factor=PAg(i,g,n)*FP(i,n)
                self.put('First deposit to reach a target',amounts[0]/factor,
                    f'Future target {fmt(amounts[0])}, {n:g} year-end deposits, growth {_ps(g)}, interest {_ps(i)}.',-.29,33)
            if len(amounts)==1 and len(ns)<=1 and 0<min(rates)<=max(rates)<1:
                n=ns[0] if ns else 1
                freq=self.freq if len(self.freq)==len(rates) else []
                for j,rate in enumerate(rates):
                    for m in ([freq[j]] if freq else [1,2,4,12,52,365,0]):
                        y=effective(rate,m)
                        msg=f'Option {LET[j]} at {_ps(rate)}, {FREQUENCIES[m]} compounding, {n:g} years.'
                        if freq and ('highest' in self.words or 'higher' in self.words) and y<max(effective(b,a) for a,b in zip(freq,rates)):continue
                        self.submit([Result('Future value',amounts[0]*FP(y,n)),Result('Effective annual rate',100*y,'%')],msg,.65 if not freq else -.8,60,not freq)
                        if len(rates)>1 and j<len(rates)-1 and rates[-1]<rate and n==1:
                            self.put('Net rate after fee',100*((1+y)*(1-rates[-1])-1),msg+f' Fee {_ps(rates[-1])} on full balance.',1.05,60,'%',True)

    def loans(self):
        if self.text or not 3<=len(self.x)<=6 or min(self.x)<=0:return
        for i,d,pen in self.roles():
            money=[a for a in d if a>100]
            small=[a for a in d if a<=100]
            if len(money)==2 and money[0]>money[1] and len(small)<=1 and len(self.tagged)<=1:
                p,a=money
                for m in (self.freq or [1,12,4,2]):
                    if not m: continue
                    u=i/m
                    if a<=p*u:continue
                    n=-math.log1p(-p*u/a)/math.log1p(u)
                    if n>3600:continue
                    periods=math.ceil(n-1e-8)
                    if periods<1: continue
                    bal=(p-a*PA(u,periods-1))*FP(u,periods)
                    msg=f'Loan {fmt(p)} at {_ps(u)} per period. {periods-1} full payments of {fmt(a)}, then {fmt(bal)}.'
                    if small:msg+=f' Original plan {fmt(small[0])} periods.'
                    q=pen+(-.4 if small and small[0]>n and m==1 else .18 if m==1 else .5)
                    self.submit([Result('Payment count',periods,'n'),Result('Last payment',bal),Result('Interest paid',(periods-1)*a+bal-p)],
                                 msg,q,45,not self.freq and m!=1)
                    self.put('Payoff time',n,msg+' Fractional period result.',q+.2,45,'n',True)
            if len(money)==1 and len(small)==2 and all(isperiod(v) for v in small):
                n,k=map(int,small)
                if n>k:
                    for m in (self.freq or [12,1]):
                        if not m:continue
                        u=i/m
                        a=money[0]*AP(u,n)
                        self.put('Remaining balance',a*PA(u,n-k),f'{n} {FREQUENCIES[m]} payments of {fmt(a)}. Balance just after payment {k}.',pen+.15,44,'',not self.freq)
            if len(money)==2 and len(small)==1 and isperiod(small[0]):
                a,b=money
                n=int(small[0])
                if a>b:
                    self.submit([Result('Annual deposit to reach a future target',(a-b*FP(i,n))*AF(i,n)),Result('Loan payment after down payment',(a-b)*AP(i,n))],
                        f'Target or price {fmt(a)}, upfront amount {fmt(b)}, {n} payments at {_ps(i)}.',pen+.12,62)
                    if a>5*b and i>0:
                        self.put('Annual toll',(a+b/i)*AP(i,n),f'Cost {fmt(a)} plus perpetual annual expenses {fmt(b)} recovered over {n} years at {_ps(i)}.',pen+.19,66)
            if len(money)==3 and len(small)==1 and isperiod(small[0]) and len(self.tagged)<=1:
                p,a,s=money
                if a<p and a<s:
                    for m in (self.freq or [12]):
                        if not m:continue
                        n=int(small[0])*m
                        if n>1200:continue
                        u=i/m
                        self.put('Monthly or periodic annual worth',-p*AP(u,n)+a+s*AF(u,n),
                           f'Price {fmt(p)}, {n} {FREQUENCIES[m]} receipts of {fmt(a)}, sale {fmt(s)}, rate {_ps(u)} per period.',pen+.32,10,'',not self.freq)
            if len(d)==3 and len(money)==3 and money[1]>money[2] and money[0]>money[2] and not self.answer_pct:
                for m in (self.freq or [12]):
                    if not m:continue
                    p,a=money[1:]
                    if a>p*i/m:
                        u=i/m
                        n=-math.log1p(-p*u/a)/math.log1p(u)
                        self.submit([Result('Discounted payback',n,'n'),Result('Payment count',math.ceil(n-1e-10),'n')],
                          f'Ignoring possible size {fmt(d[0])}. Payback on {fmt(p)}, saving {fmt(a)} per {FREQUENCIES[m]} period at {_ps(u)}.',.62,45,True)
        x=self.x
        if len(x)==5 and x[0]>x[2]>x[4] and x[0]>x[1] and x[1]==x[3] and isperiod(x[1]):
            self.put('Revised loan payment',x[2]*(x[0]-x[4])/(x[0]-x[1]),'Scale by the ratio of new to old principal at equal terms.',.45,44)

    def bonds(self):
        if self.text or len(self.x) not in range(4,8) or min(self.x)<=0:return
        x=self.x
        money=[v for v in x if v>100]
        small=[v for v in x if v<=100]
        if len(money)==2 and len(small) in (2,3,4):
            face,price=money
            if not .1<=price/face<=2.5:return
            for m in (self.freq or [1,2,4,12]):
                if not m:continue
                rate=small[0]
                n=small[-1]
                if not isperiod(n) or n*m>360:continue
                rest=small[1:-1]
                if rest and not all(any(abs(v-t)<1e-6 for t in (m,12/m,rate/m)) for v in rest):continue
                if len(rest)==2 and abs(rest[0]-rate/m)>1e-6:continue
                rs=ann_rates(price,face*rate/100/m,int(n*m),face)
                if len(rs)!=1:continue
                y=rs[0]
                msg=f'Face {fmt(face)}, price {fmt(price)}, coupon {rate:g}% annually, {int(n*m)} {FREQUENCIES[m]} coupons.'
                # Both alternatives are valid yields. Prioritize the course annual convention.
                self.put('Effective annual bond yield',100*((1+y)**m-1),msg,-.95 if rest else .12,43,'%',not rest and not self.freq)
                self.put('Periodic bond yield',100*y,msg,.53,43,'%',True)
                self.put('Nominal annual yield',100*m*y,msg,.73,43,'%',True)
        if len(money)==1 and len(small) in (3,4):
            face=money[0]
            c,n,r=small[:3]
            if not isperiod(n) or n>360 or r>70:return
            for m in (self.freq or [1,2,4,12]):
                if not m:continue
                if len(small)==4 and abs(small[3]*m-r)>.0001:continue
                for count,cr in [(int(n*m),c/m),(int(n),c)]:
                    if count>720:continue
                    for now in (False,True):
                        if self.due and not now or self.end and now:continue
                        j=r/(100*m)
                        price=face*(cr/100*PA(j,count)*(1+j if now else 1)+PFz(j,count-int(now)))
                        msg=f'Face {fmt(face)}, {count} coupons at {cr:g}% each, yield {_ps(j)} per period. First coupon '+('now.' if now else 'one period from now.')
                        self.put('Bond price',price,msg,(-.37 if len(small)==4 else .08)+(.22 if now else 0),42,'',not self.freq or now and not self.due)

    def schedules(self):
        x=self.x
        if self.text:return
        if len(x)>=5 and len(self.tagged)>1 and len(self.tagged)*2+2==len(x):
            rates=[x[k]/100 for k in self.tagged]
            flows=[v for k,v in enumerate(x) if k not in self.tagged]
            when=flows.pop(0)
            if int(when)==when and 0<=when<=len(rates) and min(rates)>-1:
                p=1
                total=flows[0]
                factors=[1]
                for f,i in zip(flows[1:],rates):
                    p*=1+i
                    total+=f/p
                    factors.append(p)
                self.put('Equivalent value at specified date',total*factors[int(when)],f'Value at period {int(when)}. One rate per interval and signed cash flows starting today.',-.65,64)
        if len(x)>45:return
        if len(x)>=4 and not self.tagged and min(x)>0 and x[0]>max(x[1:]):
            val=payback([-x[0]]+x[1:])
            if val is not None:
                info='Price '+fmt(x[0])+', then annual savings '+shortnums(x[1:])+'.'
                if not self.end:self.put('Simple payback',val,info+' Savings throughout year.',(.52 if len(x)==5 and isperiod(x[4]) and min(x[1:4])>100*x[4] else -.7),12,'n',not self.clue)
                self.put('Year-end payback',math.ceil(val-1e-10),info+' Savings at year end.',.12,12,'n',not self.clue)
        if len(x)==6 and min(x)>0 and not self.tagged and x[-1]>max(x[:-1]):
            net=sum(x[:3])-sum(x[3:5])
            if 0<net<x[5]:
                self.put('Simple payback',x[5]/net,'First three savings less two expenses = '+fmt(net)+' per year. Purchase cost '+fmt(x[5])+'.',-.28,12,'n',True)
        if len(self.tagged)>1 and len(x)>10:return
        for i,d,pen in self.roles():
            if (min(d or [0])<0 or len(d)>4) and len(d)>2 and isperiod(d[0]) and d[0]<=len(d)-2:
                t=int(d[0])
                self.put('Equivalent value at specified date',sum(c*mv(i,t-j) for j,c in enumerate(d[1:])),
                    f'First number is the target period {t}, followed by the signed timeline at {_ps(i)}.',pen-.56,30,'',True)
            if not d or min(d)<0:continue
            if len(d)>=3 and min(d)>=0 and len(d)<=25 and (max(d)>100 or len(set(round(b-a,5) for a,b in zip(d,d[1:])))==1) and (len(set(d))==1 or max(d[1:])<5*d[0] or d[0]==0):
                s=sum(c*PF(i,k) for k,c in enumerate(d,1))
                self.submit([Result('Present worth from year 1',s),Result('Future worth from year 1',s*FP(i,len(d)))],
                     'Amounts at the end of years 1 through '+str(len(d))+' at '+_ps(i)+'.',pen+(.02 if len(set(round(b-a,5) for a,b in zip(d,d[1:])))==1 else .86),30,True)
            if len(d)==2 and min(d)>0:
                a,b=d
                if a>b and b>50:
                    self.submit([Result('Capitalized value of net benefits',(a-b)/i),Result('Infinite present cost',a+b/i)],
                        f'{fmt(a)} and {fmt(b)} with annual perpetuity at {_ps(i)}.',pen+.05,37)
            if len(d)==3:
                a,b,c=d
                if a>c>100 and isperiod(b) and b<120 and a>c*FP(i,b):
                    self.put('Annual deposit to reach a future target',(a-c*FP(i,b))*AF(i,b),
                         f'Target {fmt(a)} in {b:g} years with {fmt(c)} today. Annual deposits at {_ps(i)}.',pen+.17,62,'',True)
                if isperiod(a) and b>100 and isperiod(c) and a<c:
                    self.put('Present worth of deferred annuity',b*PA(i,c)*PFz(i,a-1),
                        f'{int(c)} payments of {fmt(b)}, first at t = {int(a)}, discounted at {_ps(i)}.',pen-.22,29)
                if max(d)>100 and len(self.tagged)<=1:
                    for k in range(3):
                        n=d[k]
                        if not isperiod(n) or n>200:continue
                        u,w=d[:k]+d[k+1:]
                        if max(u,w)<=n:continue
                        for a,b in [(u,w),(w,u)]:
                            if a<=b or b<=0:continue
                            self.put('Infinite maintenance present cost',a+b/math.expm1(n*math.log1p(i)),
                               f'Initial {fmt(a)}, service {fmt(b)} every {int(n)} years forever, discounted at {_ps(i)}.',pen+.3,5)
                            if a/b<=n:
                                self.put('Simple payback',a/b,f'Cost {fmt(a)}, savings {fmt(b)}, life {int(n)} years.',pen+.65,12,'n',True)
                a,b,c=d
                if isperiod(a) and isperiod(c) and a>=c and a%c==0 and b>a:
                    self.put('Future worth of spaced deposits',b*FA(FP(i,c)-1,a/c),f'{fmt(b)} every {c:g} years for {a:g} years at {_ps(i)}.',pen-.25,56)
            if len(d) in (4,5):
                a,n,b,k=d[:4]
                if isperiod(n) and isperiod(k) and a>n and b>k:
                    if len(d)==4 or d[-1]==n+k:
                        y=a*PA(i,n)+b*PA(i,k)*PF(i,n)
                        self.submit([Result('Present worth of two series',y),Result('Future worth of two series',y*FP(i,n+k))],
                               f'First {int(n)} payments of {fmt(a)}, then {int(k)} of {fmt(b)} at {_ps(i)}.',pen-.45,63)
                    if n==k and a>b:
                        self.put('Annual deposit to reach a future target',(a-b*FP(i,n))*AF(i,n),f'Target {fmt(a)}, starting deposit {fmt(b)}, then {int(k)} year-end payments at {_ps(i)}.',pen-.53,62)
                b=d[1]
                if isperiod(a) and b>a and isperiod(k) and isperiod(d[2]) and d[2]==a*k:
                    self.put('Present worth of periodic maintenance',b*PA(FP(i,a)-1,k),
                          f'Every {int(a)} years, {int(k)} payments of {fmt(b)}, rate {_ps(i)}.',pen-.45,56)
                if len(d)==5 and isperiod(a) and d[1]+d[3]==d[2] and d[1]+(a-1)*d[3]==d[-1]:
                    self.put('Present worth of increasing payments',(d[1]+d[3]*AG(i,a))*PA(i,a),f'Year 1 amount {fmt(d[1])}, increasing by {fmt(d[3])} over {a:g} years.',pen-.65,31)
                if len(d)==4 and max(d)>100 and min(d)>0:
                    for ni in [0,1,3]:
                        n=d[ni]
                        if not isperiod(n) or n>150:continue
                        p,b,g=d[:ni]+d[ni+1:]
                        if not p>b>g:continue
                        v=(b+g*AG(i,n))*PA(i,n)-p
                        self.submit([Result('Net present worth with gradient',v),Result('Annual worth with gradient',v*AP(i,n))],
                          f'Price {fmt(p)}, first saving {fmt(b)}, annual increase {fmt(g)} for {n:g} years at {_ps(i)}.',pen-.44,31)
                        self.put('Simple payback',p/(b-g),f'Cost {fmt(p)} and annual net {fmt(b-g)}. Assumes no net salvage in payback.',pen+.48,12,'n',True)
            if len(d)==5 and d[0]>d[1]>d[2]>0 and len(self.tagged)<=1 and isperiod(d[4]) and d[0]>100:
                p,s,c,sal,n=d
                self.put('Simple payback',p/(s-c),f'Cost {fmt(p)}, net annual savings {fmt(s-c)}.',pen-.25,12,'n')
            if len(d)==5 and d[0]>0 and d[1:]==list(range(int(d[1]),int(d[1])+4)):
                self.put('Present value of withdrawals',d[0]*PA(i,4)*PFz(i,d[1]-1),f'Four withdrawals of {fmt(d[0])} starting in year {d[1]:g}.',pen-.44,29)
            # Deposit series followed by withdrawals with explicitly listed dates.
            if len(d)>=6 and d[0]==1 and isperiod(d[1]) and d[2]==len(d)-4 and d[3]>0 and min(d[4:])>d[1] and max(d[4:])<=600:
                self.put('Annual deposit',sum(d[3]*PF(i,j) for j in d[4:])/PA(i,d[1]),
                    f'Deposits years 1 to {int(d[1])}. Withdraw {fmt(d[3])} on dates '+shortnums(d[4:])+'.',pen-.45,65)
            if len(d)>=5 and d[0]>max(d[1:]) and max(d[1:])<=100 and min(d[1:])>0 and d[2]==d[1]+1 and d[3]<d[1]:
                self.put('Annual deposit',d[0]*sum(PF(i,k) for k in d[1:3])/sum(PF(i,k) for k in d[3:]),
                    f'Two receipts of {fmt(d[0])}, deposits at '+shortnums(d[3:])+'.',pen-.25,65)
            if len(d)==7:
                p,years,a,b,k,fee,step=d
                if isperiod(years) and years<=80 and isperiod(k) and years*12%k==0 and min(p,a,b)>fee>=step:
                    rate=i/12
                    n=years*12
                    fv=p*FP(rate,n)+(a-fee-step*AG(rate,n))*FA(rate,n)+b*FA(FP(rate,k)-1,n/k)
                    self.put('Future worth of monthly savings',fv,f'{n:g} months at {_ps(rate)}. Starting cash {fmt(p)}, deposits {fmt(a)} monthly plus {fmt(b)} every {k:g} months, fee starts at {fmt(fee)} and rises by {fmt(step)}.',pen-.46,68)
            if len(d)==6 and min(d)>0 and d[2]==7 and d[3] in (360,365,366) and isperiod(d[4]) and d[4]<=7 and isperiod(d[5]) and d[5]<=100:
                val=d[0]*d[1]*sum((1+i/d[3])**(7*d[5]-7*j-k) for j in range(int(d[5])) for k in range(int(d[4])))
                self.put('Future worth of weekday deposits',val,f'{d[0]:g} contributors for {d[5]:g} weeks with daily compounding.',pen-.45,57)


    def extra_models(self):
        x=self.x
        if self.text or len(x)>45:return
        # A single rate and a target multiplier. The simple and continuous
        # solutions for doubling require the compounding detail.
        if len(x) in (1,2) and min(x)>0:
            for i,d,pen in self.roles(100):
                factor=d[0] if d else 2
                if not 1<factor<=10:continue
                if 'simple' in self.words or not self.freq:
                    self.put('Simple interest periods needed',(factor-1)/i,f'To multiply by {factor:g} at {_ps(i)} simple interest.',pen+.57,27,'n',not d)
                if 'simple' not in self.words:
                    for m in (self.freq or [1,0]):
                        r=effective(i,m)
                        self.put('Compound periods needed',math.log(factor)/math.log1p(r),
                          f'To multiply by {factor:g} at {_ps(i)}, {FREQUENCIES[m]} compounding.',pen+.48,26,'n',not d or not self.freq)
        # Inverse F/A is monotone for more than one payment.
        if len(x)==3 and not self.tagged and min(x)>0:
            for j,n in enumerate(x):
                if not isperiod(n) or not 2<=n<=120:continue
                a,f=sorted(x[:j]+x[j+1:])
                if a<=n or f<=a*n or f>a*FA(1,n):continue
                lo,hi=0.,1.
                for _ in range(58):
                    v=(lo+hi)/2
                    if a*FA(v,n)>f:hi=v
                    else:lo=v
                self.put('Effective annual rate from deposits',100*hi,
                     f'{n:g} equal payments of {fmt(a)} at year-end grow to {fmt(f)}.',.05,28,'%',True)
        # Without % signs, permit two small entries to be growth and interest.
        if len(x)==4 and min(x)>0 and not self.tagged and sum(v>100 for v in x)==1:
            a=max(x)
            x=[a]+[v for v in x if v!=a]
            for n,g,i in ((x[3],x[1],x[2]),(x[2],x[1],x[3]),(x[1],x[2],x[3])):
                if not isperiod(n) or i>50 or g>50:continue
                pay=PAg(i/100,g/100,n)
                fv=pay*FP(i/100,n)
                self.submit([Result('First deposit to reach a target',a/fv),Result('Future worth of growing payments',a*fv),Result('Present worth of growing payments',a*pay)],
                    f'{n:g} payments. Growth {g:g}%, interest {i:g}%. Amount {fmt(a)}. Add % to confirm.',.21,33,True)
        x=self.x
        if len(x)==5 and self.tagged==[1,2,4] and x[0]>100 and isperiod(x[3]):
            salary,k,g,n,r=x
            a=salary*k/100
            self.put('Future value of salary contributions',a*PAg(r/100,g/100,n)*FP(r/100,n),
                f'Deposit {k:g}% of {fmt(salary)} at year-end. Salary grows {g:g}% annually over {n:g} years, earning {r:g}%.',-.5,33)
        if len(x)==5 and self.tagged==[2,4] and min(x)>0 and x[1]>100 and isperiod(x[3]) and x[3]<=50:
            price,count,g,n,i=x
            for m in [12,1]:
                self.put('Present worth of growing sales',price*count*PAg(i/100,g/100,n*m),
                    f'First sales {price:g} × {count:g}. Growth {g:g}% and discount {i:g}% per period over {n*m:g} periods.',.1,33,'',True)
        if len(x)==8 and self.tagged==[1,3,4,5] and x[0]>x[2]>100 and isperiod(x[-1]) and 1<=x[6]<=12:
            self.salary_plan(*x)
        if len(x)==7 and self.tagged==[1,3,4,5] and x[0]>x[2]>100 and isperiod(x[-1]):
            self.salary_plan(*x[:6],6,x[-1])
        if len(self.tagged)>1:return
        for i,d,pen in self.roles():
            if not 3<=len(d)<=45:continue
            # Single amounts and inclusive payment windows with explicit dates.
            if len(d) in (3,4) and d[0]>100 and isperiod(d[1]) and isperiod(d[2]) and d[1]<d[2]:
                a,start,end=d[:3]
                t=d[3] if len(d)==4 else 0
                if 0<=t<=1200 and int(t)==t:
                    val=a*PA(i,end-start+1)*mv(i,t-start+1)
                    self.put('Present value at target date' if t<start else 'Future value at target date',val,
                        f'{fmt(a)} each period, first {start:g}, last {end:g}. Value at t = {t:g} using {_ps(i)}.',pen-.31,29)
            if len(d)%2==0 and len(d)<=20 and min(d)>=0:
                for times,cash in [(d[::2],d[1::2]),(d[1::2],d[::2])]:
                    if not all(isperiod(t) for t in times) or not all(a<b for a,b in zip(times,times[1:])) or min(cash)<=max(times):continue
                    for m in (self.freq or [1,12,4,2]):
                        r=effective(i,m)
                        p=sum(c*PF(r,t) for t,c in zip(times,cash))
                        extra=0 if m==1 or self.freq else .39
                        self.submit([Result('Present worth of dated amounts',p),Result('Future worth at last date',p*FP(r,times[-1])),
                                  Result('Annual worth of dated amounts',p*AP(r,times[-1]))],
                            f'Amounts {shortnums(cash)} at dates {shortnums(times)}. {_ps(i)}, {FREQUENCIES[m]} compounding.',pen+extra,30,True)
            if len(d)>=3 and d[0]==0 and min(d)>=0 and max(d)>0:
                cf=d[1:]
                p=sum(v*PF(i,k) for k,v in enumerate(cf,1))
                self.submit([Result('Present worth from signed timeline',p),Result('Future worth of timeline',p*FP(i,len(cf))),
                           Result('Annual worth of timeline',p*AP(i,len(cf)))],
                    'Cash flows starting at time 0. Rate '+_ps(i)+'.',pen-.15,30)
            if len(d)==6 and d[0]>d[2]>=0 and d[3]>d[5]>=0 and isperiod(d[1]) and isperiod(d[4]) and min(d[0],d[3])>100:
                a,n,s,b,k,v=d
                self.model(3,dict(i=i,a=[a,n,0,s],b=[b,k,0,v],h=n,sa=None,sb=None),
                    f'Two rows with price, life and resale. No annual expenses. MARR {_ps(i)}.',pen+.12,5,True)
            if len(d)==7 and isperiod(d[1]) and d[2]>max(d[3:]) and min(d[3:])>0 and d[0]>100:
                a,n,p=d[:3]
                c=sum(d[3:])
                self.submit([Result('Present worth of new costs',-p-c*PA(i,n)),Result('Net present worth of cost reduction',(a-c)*PA(i,n)-p)],
                    f'Old expense {fmt(a)}. Spend {fmt(p)} now and {fmt(c)} a year over {n:g} years at {_ps(i)}.',pen-.1,10,True)
            if len(d)==5 and d[0]>d[1]>0 and d[2]>d[3]>0 and isperiod(d[4]) and d[2]>d[0] and d[3]>d[1]:
                a,b,c,e,n=d
                rates=ann_rates(c-a,e-b,int(n))
                if len(rates)==1:
                    self.put('Incremental IRR',100*rates[0],f'Extra investment {fmt(c-a)}. Extra savings {fmt(e-b)} for {n:g} years.',pen+.1,8,'%',True)

    def salary_plan(self,salary,g,gift,share,f,r,month,n):
        if n>80 or r<=0:return
        u=r/1200
        i=effective(r/100,12)
        a=salary/12*(share/100)*FA(u,12)
        extra=gift*f/100*FPz(u,12-month)
        val=a*PAg(i,g/100,n)*FP(i,n)+extra*FA(i,n)
        self.put('Future worth of monthly savings and yearly gifts',val,
            f'Monthly saving of {share:g}% of salary, increasing {g:g}% each year. Save {f:g}% of a gift in month {month:g}. {r:g}% compounded monthly, {n:g} years.',.28,68,'',True)

    def balance_sheet(self):
        if self.text:return
        x=self.x
        if len(x) in (4,5) and min(x)>100 and not self.tagged:
            ca,la,cl,e=x[:4]
            other=x[4] if len(x)==5 else 0
            debt=ca+la-cl-e-other
            if debt>=0:
                self.submit([Result('Total assets',ca+la),Result('Long-term debt',debt),Result('Working capital',ca-cl)],
                    f'Current assets {fmt(ca)}, long-term assets {fmt(la)}, current liabilities {fmt(cl)}, equity {fmt(e)}, other long-term loans {fmt(other)}.',.49,15,True)
        # Two side-by-side columns. Recover the section lengths from the
        # printed subtotals, then verify equity before accepting the layout.
        if len(x)<17 or len(x)>42 or min(x)<0:return
        age,life,sal,rate=x[:4]
        if not(isperiod(age) and isperiod(life) and age<=life and 0<rate<100):return
        v=x[4:]
        for k in range(2,min(len(v)//2,10)):
            cl=v[2*k+1]
            if not cl or abs(sum(v[1:2*k:2])-cl)>.51:continue
            for pos in range(2*k+2,len(v)-5):
                ca=v[pos]
                if abs(sum(v[:2*k+1:2])+sum(v[2*k+2:pos])-ca)>.51:continue
                mortgage,land,plant,eq=v[pos+1:pos+5]
                equity=v[-1]
                if plant<=sal or abs(sum(v[pos+5:-1])-equity)>.51:continue
                building=plant-age*(plant-sal)/life
                machines=eq*(1-rate/100)**age
                assets=ca+land+building+machines
                self.submit([Result('Total assets',assets),Result('Long-term debt',assets-cl-equity-mortgage),
                       Result('Plant book value',building),Result('Equipment book value',machines)],
                    f'Checked current assets {fmt(ca)}, liabilities {fmt(cl)} and equity {fmt(equity)} against the line items. Land {fmt(land)}. Plant straight-line, equipment declining at {rate:g}%, both {age:g} years old. Mortgage {fmt(mortgage)}.',-.62,15)
                return

    def statements(self):
        x=self.x
        if self.text or min(x)<0:return
        if len(x)==2 and max(x)>100 and 0<min(x)<=60:
            p,t=max(x),min(x)
            if not self.tagged or self.x[self.tagged[0]]==t:
                self.submit([Result('Income tax',p*t/100),Result('Net income after taxes',p*(1-t/100))],
                    f'Income before taxes {fmt(p)}. Tax rate {t:g}%.',.22,16,True)
        if len(x) in (3,4) and not self.tagged and x[0]>x[1]>x[2]>0 and sum(x[1:])<x[0] and x[1]>100:
            title='EBITDA' if len(x)==3 else 'EBIT'
            self.put(title,x[0]-sum(x[1:]),'Sales less cost of goods, operating expenses'+(' and depreciation.' if len(x)>3 else '.'),.18,16,'',True)
        if len(x)==6 and x[0]>100 and x[1]<20 and isperiod(x[2]) and x[2]==x[3]+1 and 0<x[5]<=x[4]<=50:
            p,c,n,k,r,j=x
            self.put('Bond price',p*c/100*(1+PA(j/100,k))+p*PF(j/100,k),
                f'{n:g} coupons starting now. Face {fmt(p)}, coupon {c:g}%, {r:g}% nominal and {j:g}% per period. Repay in {k:g} periods.',-.72,42)

    def other_flows(self):
        if self.text or len(self.tagged)>1:return
        for i,d,pen in self.roles():
            if len(d)==3 and d[0]>100 and isperiod(d[1]) and isperiod(d[2]) and d[1]+d[2]<=180:
                a,n,k=d
                self.put('Future worth after deposits stop',a*FA(i,n)*FP(i,k),
                   f'Deposit {fmt(a)} each year for {n:g} years. Leave the balance for {k:g} more at {_ps(i)}.',pen+.18,29,'',True)
            if len(d) in (4,7):
                a,b,p,q=d[-4:] if len(d)==4 else d[2:6]
                if isperiod(a) and isperiod(b) and a<b<=250 and min(p,q)>b:
                    n=b-a+1
                    grad=(q-p)/(n-1)
                    aw=p+grad*AG(i,n)
                    desc=f'From period {a:g} to {b:g}, payments run from {fmt(p)} to {fmt(q)} at equal steps of {fmt(grad)}. Rate {_ps(i)}.'
                    if len(d)==4:
                        self.put('Annual worth over payment years',aw,desc,pen-.38,31)
                    elif d[0]<0 and d[1]==0 and isperiod(d[-1]) and d[-1]>=b:
                        val=d[0]*FP(i,d[-1])+aw*FA(i,n)*FPz(i,d[-1]-b)
                        self.put('Net future worth with deferred gradient',val,desc+f' Include {fmt(d[0])} today, value at {d[-1]:g}.',pen-.45,31)
            if len(d)==7 and d[0]>d[1]>0 and isperiod(d[2]) and d[3]>0 and d[4]>d[5]>0 and isperiod(d[6]) and d[4]==(d[6]-1)*d[5]:
                p,a,n,b,c,g,k=d
                def residual(r):
                    return b/r+(c-g*AG(r,k))*PA(r,k)-a*PA(r,n)-p
                lo,hi=.00000001,4.
                if residual(lo)>0>residual(hi):
                    for _ in range(64):
                        mid=(lo+hi)/2
                        if residual(mid)>0:lo=mid
                        else:hi=mid
                    self.put('IRR with perpetual revenue',hi*100,
                        f'Cost {fmt(p)} now plus {fmt(a)} for {n:g} years. Annual revenue {fmt(b)} forever plus {fmt(c)} falling by {fmt(g)} to zero over {k:g} years.',pen-.46,2,'%',True)

    def dated_series(self):
        if self.text:return
        if (self.clue_name=='Nominal rate' or (len(self.x)==3 and self.answer_pct and not self.clue and min(self.x)>0 and max(self.x)>100)) and len(self.tagged)==1:
            rate=self.x[self.tagged[0]]
            self.put('Nominal annual rate',rate,'Rate as quoted, before accounting for compounding. Confirm it is stated as nominal.',.53,38,'%',True)
        if len(self.tagged)>1:return
        for i,d,pen in self.roles():
            if not d or min(d)<0: continue
            if len(d)==2:
                for v,n in [d,d[::-1]]:
                    if not isperiod(n) or n>120 or not v:continue
                    if v<100 and (not self.freq or 365 in self.freq):
                        value=v*FA(i/365,365*n)
                        self.put('Future worth of daily deposits',value,
                            f'{fmt(v)} every day for {n:g} years. Nominal {_ps(i)}, 365 deposits per year. First deposit tomorrow.',pen+.47,28,'',not self.freq)
                    if n<=75 and v>n:
                        self.put('Annual worth of arithmetic gradient',v*AG(i,n),
                           f'Start with zero in year one. Increase by {fmt(v)} each year for {n:g} years at {_ps(i)}.',pen+.72,31,'',True)
            if len(d)==3:
                a,b,c=d
                if isperiod(a) and a in (2,4,12,52,365) and isperiod(b) and b<=100 and c>0:
                    self.put('Present worth of periodic savings',c*PA(i,a*b),
                      f'{a:g} savings of {fmt(c)} per year for {b:g} years. Rate {_ps(i)} per payment period.',pen+.22,28,'',True)
            if len(d)==5 and d[0]>100 and d[1]>100 and isperiod(d[2]) and d[2]>d[4]>=d[3]>0 and isperiod(d[3]) and isperiod(d[4]):
                p,f,t,a,b=d
                val=(p+f*PF(i,t))*FPz(i,a-1)/PA(i,b-a+1)
                self.put('Equal payments equivalent to two amounts',val,
                     f'{fmt(p)} today plus {fmt(f)} at t = {t:g}. Replace with equal payments from {a:g} to {b:g} at {_ps(i)}.',pen-.62,29)
            if len(d)>=7 and len(d)%3==1 and isperiod(d[0]):
                target=d[0]
                pairs=list(zip(d[1::3],d[2::3],d[3::3]))
                if not all(p>0 and isperiod(a) and isperiod(b) and b>=a and p>max(a,b) for p,a,b in pairs):continue
                total=sum(p*PA(i,b-a+1)*mv(i,target-a+1) for p,a,b in pairs)
                title='Present worth at target date' if target<min(a for _,a,b in pairs) else 'Future worth at target date'
                summary=', '.join(f'{fmt(p)} from {a:g} to {b:g}' for p,a,b in pairs)
                self.put(title,total,f'Value at t = {target:g}, rate {_ps(i)}. Payment windows include both endpoints. '+summary+'.',pen-.46,63)

    def repeated_facts(self):
        """Recognize redundant dates or repeated facts only with corroborating
        structure. Do not deduplicate equal payments on a timeline."""
        x=self.x
        if self.text or self.G!=1 or min(x)<0 or len(x)<4 or len(x)>24:return
        # Templates cover explicitly repeated durations, ranges, and subtotals.
        # Each reduction must explain what was dropped. Never try arbitrary subsets.
        candidates=[]
        def add(positions,note):
            keep=[z for j,z in enumerate(self.p) if j not in positions]
            if len(keep)>=3:
                candidates.append((' '.join(format(t.x,'.14g')+('%' if t.kind=='r' else '') for t in keep),note))
        if len(x)==5 and self.tagged==[2] and x[0]>100 and isperiod(x[1]) and x[3]==x[1] and x[4]==x[3]+1:
            add([3,4],'Last date repeats the term and names the start of the following year.')
        if len(x)==7 and len(self.tagged)==3 and x[0]>100 and x[1]==x[-1] and isperiod(x[1]):
            add([6],'Repeated investment term.')
        if len(x)==5 and x[1]==x[3] and isperiod(x[1]) and x[0]>100 and x[2]>100 and not self.roots:
            add([3],'Term stated twice.')
        if len(x)==5 and len(self.tagged)==2 and self.tagged[-1]==4 and x[self.tagged[0]]==x[4] and max(x)>100 and self.tagged[0]>0:
            add([4],'Same rate repeated.')
        if len(x)==10 and x[2]==1 and x[3]==x[1] and x[6]==x[1]+1 and x[7]==x[1]+x[5] and x[9]==0:
            add([2,3,6,7,9],'Consecutive date ranges agree with both durations. Value today.')
        if len(x)==7 and x[0]==x[3] and x[4]==x[3]+x[2]-1 and x[5]==0 and self.tagged==[6]:
            add([3,4,5],'Repeated start and end dates agree with payment count. Value today.')
        if len(x)>=9 and x[:2]==x[2:4] and x[1]==x[4] and x[-2]==x[-1] and isperiod(x[1]):
            add([2,3,4,len(x)-1],'Repeated saving window and last withdrawal date.')
        if len(x) in (8,10) and self.tagged[:3]==[1,3,4] and x[1]==x[4] and x[6]==0 and x[7]+1==x[2]:
            add([4,6,7]+list(range(8,len(x))),'Repeated coupon. Payments run from zero through the last date.')
        if len(x)==7 and self.tagged==[2,5] and x[0]==1 and x[3]==x[6] and x[4]>x[3]:
            add([0,6],'First payment is at period one. Same duration stated twice.')
        if len(x)==12 and x[2]==1 and x[4]==2 and x[0]==x[6]==x[8]+1 and x[1]==x[7] and x[5]==x[9] and x[3]-x[1]==x[5] and x[10]==x[1]+x[5]*x[8]:
            add([2,4,6,7,8,9],'First, second and final receipts confirm the arithmetic gradient.')
        if len(x)==11 and self.tagged==[2] and x[0]>0 and x[1]>0 and min(x[3:5])>max(x[:2]) and isperiod(x[5]) and isperiod(x[6]):
            add([0,1],'Assuming the two values before MARR are model sizes. Check the cost table.')
        if len(x)==7 and self.tagged==[1,2,6] and x[0]>100 and x[5]>100 and x[3] in [1,3,6,12] and abs(x[2]*12/x[3]-x[1])<1e-6:
            add([6],'Assuming the last percentage is the comparison rate, outside the bond yield calculation.')
        if len(x)==6 and x[1]==x[3] and isperiod(x[1]) and min(x[0],x[4])>x[2]>100 and self.tagged==[5]:
            add([3],'Repeated ownership duration.')
        if len(x)==10 and self.tagged==[1,4,5,6] and x[2]==x[3]+1==x[-1] and x[1]==x[5] and x[7]==0 and x[8]==x[3]:
            add([5,7,8,9],'Coupon and term restated. Dates include the current coupon.')
        if len(x)==5 and x[2]==x[4] and isperiod(x[2]) and x[0]>x[1]>x[3]>100 and len(self.tagged)==1:
            add([4],'Repeated service life.')
        for given,why in candidates:
            try:
                f=MainCalculator(given,' '.join(self.groups[0][0]),self.request)
                f.run_models(False)
                for h in f.top.values():
                    if h.score>1.6:continue
                    self.keep(Hyp(h.score+.14,h.hits,why+' Kept '+given+'. '+h.setup,h.jump,True))
            except (InputError,ArithmeticError,ValueError):continue

    def combined(self,results,setup,prior,jump,risk):
        # Only join outputs computed together from a single interpretation.
        # A close fit from another interpretation stays an alternative.
        if not self.multi or self.G!=1 or len(results)<2:return
        names=[z.name for z in results]
        ask=self.request.lower()
        if names[:2]==['Current ratio','Equity ratio']:
            chosen=results[:2]
        elif names[0].startswith('PW cost A over') and names[1]=='Annual cost B':
            chosen=results[:3]
        elif names[0].startswith('Net annual worth of machine'):
            chosen=results[:2]
        elif names[-1]=='Lower cost alternative':
            chosen=results
        elif names[0].startswith(('PW • high','Infinite PW cost A','Annual net revenue','Precise ERR','Present cost of machine A','Each loan payment')):
            chosen=results[:2]
        elif names[0]=='IRR of A' and names[1].startswith('Incremental'):
            chosen=results[:3]
            if len(chosen)==3 and chosen[2].name=='Selected project' and self.text:
                if not option_gaps(chosen[1].x,chosen[1].unit,self.groups[0]):
                    chosen=[chosen[0],chosen[2]]
        elif names[0].startswith('Annual cost of machine A'):
            chosen=results[:2]
        elif 'Declining balance book value' in names and 'Declining balance depreciation charge' in names:
            if not ('book value' in ask and ('charge' in ask or 'expense' in ask)):return
            if len(self.x)!=3:return
            chosen=[z for z in results if z.name in ('Declining balance book value','Declining balance depreciation charge')]
        elif 'Income tax' in names and 'Net income after taxes' in names:
            chosen=[z for z in results if z.name in ('Income tax','Net income after taxes')]
        elif 'New in last period' in names and 'Cumulative adopters' in names:
            chosen=[z for z in results if z.name in ('New in last period','Cumulative adopters')]
        elif names[:2] in (['Units sold','ATAR profit'],['Economic life A','Minimum EAC A'],['Best interval','Minimum cost per time']):
            chosen=results[:2]
        elif names[0].startswith('Book value after year'):
            chosen=results[:2]
        elif names[0]=='Interest on payment' and 'principal' in ask and 'interest' in ask:
            chosen=results[:2]
        else:
            chosen=[]
        if 'PW of timeline' in names and any(t in ask for t in ('worth','pw','aw','fw')):
            pat=[r'\bpw\b|present worth',r'\baw\b|annual worth',r'\bfw\b|future worth']
            chosen=[z for z,p in zip(results[2:5],pat) if re.search(p,ask)]
        if len(chosen)<2:return
        paired_table=(jump in (3,5,8) and (len(self.groups[0][0])>=6 or self.text)
                      and not re.search(r'\bonly\b',ask))
        if self.clue and not paired_table and not any(self.clue.search(z.name) for z in chosen):return
        if self.clue and not paired_table and not re.search(r'\band\b|both|all|/|,|\+|ratios|costs|\berrs?\b',ask):
            if not all(self.clue.search(z.name) for z in chosen):return
        if re.search(r'\b(?:precise|approx\w*)\b',ask) and not re.search(r'\band\b|both|/|,|\+',ask):return
        opts,vals=self.groups[0]
        hits=[]
        for z in chosen:
            if z.x is None or isinstance(z.x,list):return
            gaps=option_gaps(z.x,z.unit,self.groups[0])
            if len(gaps)!=1:return
            err,idx=gaps[0]
            explicit=('principal' in ask and 'interest' in ask) or ' and ' in ask
            if err>(.003 if explicit else .00055) and not round_ok(opts[idx],z.x,vals[idx]):return
            if idx in [h.index for h in hits]:return
            hits.append(Hit(0,idx,z.name,z.display(z.x),err))
        # The question's letter order is independent of result order.
        hits.sort(key=lambda h:h.index)
        key=tuple(h.index for h in hits)
        score=prior+sum(min(1.5,h.error*400) for h in hits)-.45*(len(hits)-2)
        trial=Hyp(score,tuple(hits),setup,jump,risk)
        if key not in self.batches or self.batches[key].score>score:self.batches[key]=trial

    def multiple_result(self):
        if not self.batches:return
        vals=sorted(self.batches.values(),key=lambda h:h.score)
        first=vals[0]
        if first.score>1.45:return
        # Never replace a stronger multi-root IRR with unrelated results.
        if any(len(h.hits)>1 and h.score<=first.score+.4 for h in self.top.values()):return
        r=Report()
        r.matches=[];r.chips=[];r.picks=[];r.jump=first.jump
        if len(vals)>1 and vals[1].score-first.score<.48:
            r.matches=[Match('CHECK','More than one set fits','Use one row for each printed part, or add the words that name the requested results.')]
            for h in vals[:2]:
                r.extra.append(('body',', '.join(x.title+' = '+x.shown for x in h.hits)))
            return r
        for h in first.hits:
            shown=self.groups[0][0][h.index]
            if h.title=='Selected project':shown='Project '+shown
            if h.title=='Lower cost alternative':shown='First column (A)' if shown.upper()=='A' else 'Second column (B)'
            r.matches.append(Match('CHECK' if first.risky or h.error>.001 else 'BEST FIT',
                           'Choice '+LET[h.index]+'  →  '+shown,h.title+'   •   '+h.shown,(h.index,)))
        r.extra=[('head','HOW I READ THE QUESTION'),('body',first.setup),
                 ('body','These results use the same setup. Check that the question asks for each of the amounts shown above.')]
        return r

    def course_patterns(self):
        # Keep the relative order and the units of the givens. Inferred timing
        # or an omitted sign always gets a CHECK even when the fit is close.
        if self.text:return
        if len(self.x)==6:
            worth,rate,n,price,lifespan,again=self.x
            if (0<rate<=60 and isperiod(n) and n<=200 and lifespan==n and again==rate
                    and price>100 and worth>100 and not set(self.tagged)-{1,5}):
                self.model(6,dict(i=rate/100,n=n,p=price,w=worth,s=0),
                           f'Known present worth {fmt(worth)} at {rate:g}%. Initial cost {fmt(price)} and {n:g} years of equal income. I counted each repeated fact once.',-.26,2,not self.tagged)
        if len(self.tagged)!=1:return
        t=self.tagged[0]
        x=self.x
        i=x[t]/100
        if not 0<i<=1:return
        a=x[:t]+x[t+1:]
        w=self.request.lower()
        if len(a)==3 and (self.multi or self.G>1) and (self.G>1 or len(self.groups[0][0])>=5 or 'book value' in w):
            # A charge in year n+1 is based on the balance at the end of year n.
            p=max(a)
            nums=a.copy()
            nums.remove(p)
            n,y=nums
            if p>100 and isperiod(n) and y==n+1:
                bv=p*(1-i)**n
                self.submit([Result(f'Book value after year {n:g}',bv),Result(f'Depreciation charge in year {y:g}',bv*i)],
                    f'The asset cost {fmt(p)}. Each year it loses {_ps(i)} of its remaining value. The charge in year {y:g} uses the value after year {n:g}.',-.44)
        if len(a)==3 and a[0]>max(a[1:]) and isperiod(a[1]) and isperiod(a[2]) and a[1]>a[2]:
            p,n,k=a
            n,k=int(n),int(k)
            for m in (self.freq or [1,12,4,2]):
                if not m:continue
                j=i/m
                pay=p*AP(j,n)
                bal=pay*PA(j,n-k)
                interest=pay*PA(j,n-k+1)*j
                desc=f'You borrow {fmt(p)} and make {n} {FREQUENCIES[m]} payments at {_ps(j)} per payment. The balance is measured just after payment {k}.'
                cost=-.85 if self.freq else (-.63 if (m==12 and n>=24 and n%12==0) or (m==1 and n<24) else .13)
                self.submit([Result('Each loan payment',pay),Result('Remaining balance',bal)],desc,cost,None,not self.freq)
                self.submit([Result('Interest on payment',interest),Result('Principal paid',pay-interest)],desc+' The payment minus interest is the amount that pays down the loan.',
                     cost-(.6 if 'principal' in w or 'interest' in w else 0),None,not self.freq and not w)
        if len(a)==2 and min(a)>0 and isperiod(min(a)) and max(a)>min(a) and len(set(self.freq))==2:
            # "quarterly payments compounded monthly" and the reverse order
            modes=list(dict.fromkeys(self.freq))
            pat=r'(semi[ -]?annual|annual|monthly|quarterly|weekly|daily)\s+(?:payments?|deposits?|withdrawals?|receipts?)'
            match=re.search(pat,w)
            comp=re.search(r'compound(?:ed|ing)?\s+(semi[ -]?annual|annual|monthly|quarterly|weekly|daily)',w)
            def frequency(term):
                return next(iter(freq_words(term)),1)
            k=frequency(match[1]) if match else (next((m for m in modes if m!=frequency(comp[1])),0) if comp else modes[0])
            m=next((m for m in modes if m!=k),0)
            if k and m and min(a)*k<=3600:
                j=math.expm1(math.log1p(i/m)*m/k)
                n=int(min(a)*k);v=max(a)*(1+j if self.due else 1)
                self.submit([Result('Future worth of equal payments',v*FA(j,n)),Result('Present worth of equal payments',v*PA(j,n))],
                    f'{n} {FREQUENCIES[k]} payments of {fmt(max(a))}. Interest compounds {m} times a year, so each payment period earns {_ps(j)}.',-1.5,None,not match and not comp)
        if len(a)>=2 and a[0]<0 and min(a[1:])>=0 and max(a[1:])>0:
            # Unknown final receipt for a target return. Do not infer more
            # periods than the consecutive signed amounts imply.
            need=-pw(a,i)*FP(i,len(a))
            if need>0:
                self.put('Minimum final revenue',need,
                    f'I treated {shortnums(a)} as the amounts from today onward. One more receipt in year {len(a)} earns exactly {_ps(i)} on the investment.',
                    -.6 if 'revenue' in w or 'final' in w else .5,None,'',not w)
        if len(a)==4 and a[0]==a[1] and isperiod(a[0]) and a[2]>a[0] and a[-1]==0:
            n,_,p,_=a
            self.put('Future worth of equal payments beginning now',p*FA(i,n)*(1+i),
                f'I read the repeated {n:g} as the number of deposits and the ending year. The first deposit of {fmt(p)} is today, in year 0.',-1.1,None,'',not self.due)
        if len(a)==3 and isperiod(a[0]) and isperiod(a[2]) and a[0]<a[2]<a[1]:
            k,p,n=a
            self.put('Two equal deposits',p*PA(i,n)/(1+PF(i,k)),
                f'Two equal deposits, today and in year {k:g}, cover {n:g} year-end withdrawals of {fmt(p)} at {_ps(i)}.',-.93,None,'','deposit' not in w)
        if len(a)>=4 and a[0]>max(a[1:]) and isperiod(a[-1]) and a[-1]==len(a)-1 and min(a[1:-1])>a[-1]:
            n=int(a[-1])
            for k,m in ((4,12),(1,1),(12,12)):
                if self.freq and (k not in self.freq and m not in self.freq):continue
                j=math.expm1(math.log1p(i/m)*m/k)
                balance=a[0]
                for amt in a[1:-1]:balance=balance*(1+j)-amt
                self.put('Maximum final withdrawal',balance*(1+j),
                    f'Start with {fmt(a[0])}, then withdraw {shortnums(a[1:-1])} at the end of successive periods. I used {k} periods and {m} interest calculations per year.',-.56,None,'',len(self.freq)<2)
        if len(a)>=5 and len(a)%2==1 and a[0]>max(a[1:]):
            times=a[1:];n=len(times)//2
            if times[:n]==list(range(2,2*n+1,2)) and times[n:]==list(range(1,2*n,2)):
                self.put('Deposit in each odd year',a[0]/(1+i),
                    f'Each deposit grows for one year to pay for a withdrawal of {fmt(a[0])} in the following even year.',-.86,None,'','odd' not in w)
        if len(a)==3 and isperiod(a[0]) and a[1]>a[2]>a[0] and t in (0,1):
            n,p,c=a
            self.put('Present cost of purchase and upkeep',p+c*PA(i,n),
                f'Buy for {fmt(p)} and spend {fmt(c)} at the end of every year for {n:g} years at {_ps(i)}.',-.3,None,'',not w)
        if len(a)==5 and isperiod(a[-1]) and min(a[:2])>max(a[2:4]) and min(a[2:4])>a[-1]:
            p,q,c,d,n=a
            desc=f'Prices {fmt(p)} and {fmt(q)}. Yearly costs {fmt(c)} and {fmt(d)} for {n:g} years at {_ps(i)}. No sale proceeds.'
            self.submit([Result('Present cost of machine A',p+c*PA(i,n)),Result('Present cost of machine B',q+d*PA(i,n))],desc,-.42)
            self.submit([Result('Annual cost of machine A',p*AP(i,n)+c),Result('Annual cost of machine B',q*AP(i,n)+d)],desc,-.42)
        if 8<=len(a)<=10:
            # A study date may appear in the statement and again after the table.
            for begin in range(min(2,len(a)-7)):
                pair=a[begin:begin+8]
                for p,q,c,d,n,k,s,u in (pair,pair[::4]+pair[1::4]+pair[2::4]+pair[3::4]):
                    if not (isperiod(n) and isperiod(k) and n<k and min(p,q)>max(c,d,n,k) and min(c,d,s,u)>=0 and s<=p and u<=q):continue
                    if any(v!=n for v in a[:begin]+a[begin+8:]):continue
                    target=s+(q-p)*FP(i,n)+(d-c)*FA(i,n)
                    self.put('Resale of B for equal cost',target,
                        f'The study ends in year {n:g}. A sells for {fmt(s)} then. B lasts {k:g} years, so its full-life sale price of {fmt(u)} does not apply at the earlier date.',-.84,None,'',not w)

    def review_tables(self):
        """Two alternatives with increasing upkeep, or a growing revenue stream."""
        x=self.x
        if self.text:return
        if 13<=len(x)<=16:
            # A leading count of machines may be printed before the MARR.
            start=1 if x[0]==2 and (1 in self.tagged or len(x) in (14,16) and 0 not in self.tagged) else 0
            if self.tagged and start not in self.tagged:return
            i=x[start]/100
            row=x[start+1:]
            if not 0<=i<=1 or len(row) not in (12,14):return
            p,q,a,b=row[:4]
            n,k,s,u=row[-4:]
            if not (isperiod(n) and isperiod(k) and max(n,k)<=200 and min(p,q)>max(n,k)
                    and 0<=s<=p and 0<=u<=q and min(a,b)>0):return
            width=(len(row)-8)//2
            streams=[]
            for j in range(2):
                at=4+j*width
                v=row[at:at+width]
                if width==3 and v[1]!=1:return
                streams.append((v[0],v[-1],start+at+width in self.tagged))
            if any(z[0]<0 for z in streams):return
            layouts=[streams]
            if not any(z[2] for z in streams) and any(abs(z[1])<=50 for z in streams):
                for j,z in enumerate(streams):
                    if 0<abs(z[1])<=50:
                        trial=streams[:]
                        trial[j]=(z[0],z[1],True)
                        layouts.append(trial)
            for stream in layouts:
                ans=[];descs=[]
                for name,cost,saving,life,sale,(m,delta,growth) in zip('AB',(p,q),(a,b),(int(n),int(k)),(s,u),stream):
                    if growth and not -100<=delta<=100:break
                    annual=[m*(1+delta/100)**t if growth else m+t*delta for t in range(life)]
                    if min(annual)<0:break
                    pv=sum(v*PF(i,t+1) for t,v in enumerate(annual))
                    worth=saving-(cost+pv-sale*PF(i,life))*AP(i,life)
                    ans.append(Result('Net annual worth of machine '+name,worth))
                    inc=fmt(delta)+('%' if growth else ' dollars')
                    descs.append(f'{name} lasts {life} years. Maintenance starts at {fmt(m)} and changes by {inc} each year.')
                if len(ans)==2:
                    self.submit(ans,' '.join(descs)+f' I used {_ps(i)} interest and included each resale at the end of its own life.',
                                -.48 if stream is streams else .12,None,stream is not streams)
        if self.tagged or not 6<=len(x)<=11 or min(x)<0:return
        if not (self.answer_pct or 'irr' in self.words or self.G==1 and len(self.groups[0][0])>=2):return
        if x[0]>max(x[1:]) and isperiod(x[2]) and x[2]<=150 and x[0]>x[2]:
            # Same timeline when the first duration follows the upkeep.
            x=[x[2],x[0],x[1]]+x[3:]
        # Contract length, optional physical description, investment, yearly
        # cost, first revenue, annual increase and transfer payment. Repeated
        # contract lengths belong to the same timeline.
        for k in range(1,min(4,len(x)-4)):
            n=x[0]
            if not isperiod(n) or not 2<=n<=150:continue
            p,m=x[k:k+2]
            if p<=max(x[:k]) or p<=m:continue
            tail=x[k+2:]
            for skip in range(min(4,len(tail)-2)):
                if not all(y==n for y in tail[:skip]):continue
                rem=tail[skip:]
                if len(rem)<3 or any(y!=n for y in rem[2:-1]):continue
                a,g,end=rem[0],rem[1],rem[-1]
                if not (0<=m<a<p and 0<=g<a and end<=p):continue
                cf=[-p]+[a-m+t*g for t in range(int(n))]
                cf[-1]+=end
                roots=all_rates(cf)
                if len(roots)!=1:continue
                msg=f'Pay {fmt(p)} today. Each year subtract {fmt(m)} from revenue that starts at {fmt(a)} and rises by {fmt(g)}. Add {fmt(end)} once at the end of year {int(n)}.'
                if k>1:msg+=' I left out '+shortnums(x[1:k])+' between the contract length and price. Check that these describe distance or dates.'
                self.put('IRR of a growing revenue stream',100*roots[0],msg,-.48,2,'%',True)

    def run_models(self,repeats=True):
        methods=(self.review_tables,self.course_patterns,self.inventory,self.time_models,self.loans,self.bonds,self.schedules,
                 self.extra_models,self.statements,self.balance_sheet,self.other_flows,
                 self.dated_series,self.projects,self.try_structures,self.try_streams,
                 self.try_comparisons,self.more_models,self.simple)
        if repeats:methods+=(self.repeated_facts,)
        for method in methods:
            try:method()
            except (ArithmeticError,ValueError,InputError,TypeError):
                # A model outside its mathematical domain has no vote.
                continue
            finally:TBL[0],MISS[0]=False,False


    def projects(self):
        x=self.x
        if self.text or len(x)>12:return
        if len(x)==5 and self.tagged==[4] and x[0]>x[1]>x[2]>100 and isperiod(x[3]) and 2<=x[3]<=60:
            p,a,end,n,t=x
            cf=[-p]+[a]*(int(n)-1)+[-end]
            precise,approx=err_rates(cf,t/100)
            desc=f'Possible non-simple timeline. Pay {fmt(p)} now, receive {fmt(a)} in each of years 1 to {int(n)-1}, pay {fmt(end)} in year {int(n)}. Check signs and number of receipts.'
            if approx is not None and precise is not None:
                self.submit([Result('Approximate ERR',100*approx,'%'),Result('Precise ERR',100*precise,'%')],desc,-.58,7,True)
        if len(x)==6 and 0<x[0]<100 and 0<x[1]<60 and x[2]>max(x[3:]) and min(x[3:])>=0:
            d,i,p,inst,base,g=x
            self.model(18,dict(i=i/100,a=[p,inst,d],om=f'{base}x40~{g}',sa=[],b=[],omb='',sb=[]),
                f'Purchase {fmt(p)} plus installation {fmt(inst)}. Resale drops {d:g}% from purchase price each year. Interest {i:g}%. Upkeep starts at {fmt(base)} and rises by {fmt(g)}. Compared years 1–40.',-.52,2,True)
        if len(x)==5 and not self.tagged and x[0]>x[1]>x[2]>0 and x[3]>=0 and isperiod(x[4]):
            p,s,c,sal,n=x
            if p/(s-c)<=n:
                self.put('Simple payback',p/(s-c),f'Cost {fmt(p)}, annual revenue {fmt(s)} less {fmt(c)} expenses. Excludes final resale.',-.4,12,'n')
        if len(x) in (6,7) and x[0]>max(x[1:]) and isperiod(x[2]) and x[2]<=150 and x[3]>x[5]>=0 and (not self.tagged or self.tagged==[6]):
            p,sal,n,a,g,e=x[:6]
            cf=[-p]+[a+j*g-e for j in range(int(n))]
            cf[-1]+=sal
            self.timeline(cf,x[6]/100 if len(x)==7 else None,-.52,True)
        if len(x)==5 and x[0]>100 and 0<x[1]<65 and isperiod(x[2]) and isperiod(x[3]) and 0<x[4]<65:
            a,g,k,n,i=x
            if k<n and n%k==0:
                m=n/k
                p=a*PAg(i/(100*m),g/100,n)
                msg=f'{n:g} payments over {k:g} years. First {fmt(a)}, growth {g:g}% per payment. Interest {i:g}% nominal, {m:g} times a year.'
                self.submit([Result('Present worth of growing series',p),Result('Future worth of growing series',p*FP(i/(100*m),n))],msg,-.42,32)
        for i,d,pen in self.roles():
            if not d or min(d)<0:continue
            if len(d)==3:
                a,p,t=d
                if isperiod(a) and p>max(a,t) and t==a+1:
                    self.put('Declining balance charge',p*(1-i)**a*i,
                      f'Cost {fmt(p)}. Take {_ps(i)} of the balance after {a:g} years for the charge in year {t:g}.',pen-.48,24)
            if len(d)==4 and d[1]==d[3] and isperiod(d[1]) and d[2]>d[0]>d[1]:
                w,n,p,_=d
                if n<=200:
                    receipts=(p+w)/PA(i,n)
                    rates=ann_rates(p,receipts,int(n))
                    if len(rates)==1:
                        self.roots.append(f'With known PW {fmt(w)} at {_ps(i)} and purchase {fmt(p)}, the annual receipts are {fmt(receipts)}. IRR over {n:g} years is {pc(rates[0],5)}. Check the choices and any course rounding.')
                self.model(6,dict(i=i,n=n,p=p,w=w,s=0),f'Known PW {fmt(w)}, cost {fmt(p)}, {n:g} years at {_ps(i)}.',pen-.53,2)
            if len(d)==6:
                p,b,c,g,n,s=d
                if p>b>c>0 and p>s and isperiod(n) and n<200:
                    geo=len(self.tagged)>1 or 'geometric' in self.words
                    self.model(13,dict(i=i,data=[p,n,b,s],a=c,g=g,mode='Geometric (%)' if geo else 'Arithmetic (amount)'),
                        f'Cost {fmt(p)}, annual savings {fmt(b)}, life {n:g}, salvage {fmt(s)}. Expenses start at {fmt(c)} and rise by {g:g}'+('%' if geo else '')+' per year. MARR '+_ps(i)+'.',pen-.4,3)
            if len(d) in (8,9) and isperiod(d[2]) and isperiod(d[3]) and min(d[:2])>max(d[2:]):
                a,b=[d[0],d[2],d[4]+d[6]],[d[1],d[3],d[5]+d[7]]
                h=d[8] if len(d)>8 else d[2]
                self.model(3,dict(i=i,a=a,b=b,h=h,sa=None,sb=None),
                    f'Rows read across A then B. Prices {fmt(a[0])}, {fmt(b[0])}. Lives {a[1]:g}, {b[1]:g}. Combined annual costs {fmt(a[2])}, {fmt(b[2])}. MARR {_ps(i)}, study {h:g} years.',pen-.54,5)

    def output(self):
        paired=self.multiple_result()
        if paired:return paired
        if not self.clue and self.G==1 and self.top:
            first=min(self.top.values(),key=lambda h:h.score)
            # A payment consists of principal and interest. The exact match
            # for one component can be a distractor for the other.
            if first.hits[0].title in ('Interest on payment','Principal paid'):
                for key,h in list(self.top.items()):
                    if (h.setup==first.setup and h.hits[0].title in ('Interest on payment','Principal paid')
                            and h.hits[0].title!=first.hits[0].title and h.hits[0].error<.004):
                        self.top[key]=h._replace(score=first.score,risky=True)
        r=super().output()
        r.picks=[]
        if self.G==1 and self.top and self.request and self.clue is None and not self.freq and not self.due and not self.end:
            r.extra.append(('muted','No target keyword recognized. Check the method above.'))
        if not self.top and self.roots:
            r.extra[0:0]=[('head','COMPUTED VALUE OUTSIDE THE CHOICES'),('body',self.roots[0])]
        if self.G!=1 or not self.top or len(r.matches)!=1:return r
        ranked=sorted(self.top.values(),key=lambda h:h.score)
        if r.matches[0].indexes:
            if ranked[0].hits[0].title=='Extended formula search':
                r.extra[0:0]=[('warn','Partial match only. A different use of the numbers can change this result.')]
            return r
        if len(ranked[0].hits)!=1:return r
        choices=[]
        for h in ranked:
            if h.score-ranked[0].score>=.52 or len(h.hits)!=1: continue
            choices.append(h)
        if len(choices)<2:return r
        # Each button uses the actual surviving calculation. Re-running a search
        # with a broad word like "payment" can lead to an identical ambiguity.
        r.matches=[Match('CHECK','Which words match?', 'The numbers fit more than one answer. Select the wording printed in the question.')]
        r.extra=[]
        for h in choices:
            hit=h.hits[0]
            tag=assumption(hit.title,h.setup)
            val=self.groups[0][0][hit.index]
            if hit.title=='Selected project':val='Project '+val
            choice=f'{LET[hit.index]}  →  {val}'
            rr=Report()
            rr.matches=[Match('CHECK' if h.risky or hit.error>.001 or h.score>1.8 else 'BEST FIT',
                'Choice '+choice,hit.title+'   •   '+hit.shown,(hit.index,))]
            rr.extra=[('head','IF THE QUESTION SAYS'),('body',tag),('head','HOW I READ IT'),('body',h.setup)]
            rr.jump=h.jump
            rr.chips=[]
            rr.picks=[]
            r.picks.append((tag,rr))
            r.extra.extend([('label',tag+'   →   '+choice),('muted',h.setup)])
        r.extra.append(('body','If none fits, add one or two words such as “monthly”, “first payment now” or “book value” and try again.'))
        return r

def assumption(title,setup):
    simple={
        'Periodic loan payment':'Repay a loan, first payment later',
        'Loan payment beginning now':'Repay a loan, first payment today',
        'Interest on payment':'Interest part of the payment',
        'Principal paid':'Amount that pays down the loan',
        'Annual payment on a loan':'Repay a loan each year',
        'Payment to reach a future target':'Save each year for a future goal',
        'Annual deposit to reach a future target':'Save toward a goal',
        'Loan payment after down payment':'Price minus down payment',
        'Annual capital recovery':'Recover cost less resale',
        'Present worth of equal payments':'Value today · first payment later',
        'Future worth of equal payments':'Final value of repeated payments',
        'Present worth of equal payments beginning now':'Value today · first payment now',
        'Future worth of equal payments beginning now':'Final value · first payment now',
        'Present value of one amount':'Value today',
        'Future value of one amount':'Final value',
        'Present value':'Value today','Future value':'Final value',
        'Effective annual rate':'Effective rate','Simple interest for months':'Simple interest · months',
        'PW cost A over LCM':'Present cost · first column',
        'PW cost B over LCM':'Present cost · second column',
        'Annual cost A':'Annual cost · first column','Annual cost B':'Annual cost · second column',
        'Precise ERR':'Precise ERR · project balances','Approximate ERR':'Approximate ERR · separate flows'}
    label=simple.get(title,title)
    if title=='Simple payback':
        if 'then annual savings' in setup: label='List of annual savings'
        elif 'annual revenue' in setup:label='Revenue less annual costs'
    if title=='Bond price':
        if 'First coupon now' in setup: label='First coupon now'
        elif 'First coupon one' in setup:label='First coupon later'
    m=re.search(r'\b(semiannual|annual|monthly|quarterly|weekly|daily|continuous) (?:compounding|payments|periods|coupons)',setup,re.I)
    counts=re.search(r'\b(\d+) (semiannual|annual|monthly|quarterly|weekly|daily) payments',setup,re.I)
    if counts:
        label+=f' · {counts[1]} {counts[2].lower()} payments'
        added=re.search(r'(semiannual|annual|monthly|quarterly|weekly|daily) compounding',setup,re.I)
        if added and added[1].lower()!=counts[2].lower():label+=f' · interest added {added[1].lower()}'
    elif m:label+=' · '+m[1].lower()
    elif setup.startswith('Rate ') and title in ('Present value of one amount','Future value of one amount','Present worth of equal payments'):
        label+=' · once per period'
    if setup.startswith('Option '):label=setup.split(',')[0]+' · '+label
    return label


# Choice letters may continue across parts (A–D, E–H), or a column may
# have no letters. Preserve explicit labels and otherwise give positions.
def quiz_groups(answers):
    groups=[]
    if not answers.strip():return groups
    for g in re.split(r'[|\n]+',clean(answers)):
        require(g.strip(),'Remove the empty list of answers or fill it in.')
        matches=list(re.finditer(r'(?i)(?<![a-z])\(?([a-z])[.):]\s*(?=[+$\d?.−a-z(-])',g))
        labels=[]
        if len(matches)==1 and not g[:matches[0].start()].strip():
            start=LET.index(matches[0][1].upper())
            g=g[matches[0].end():]
            count=len(read_groups(re.sub(r'(?i)\byears?\b','',g))[0][0])
            require(start+count<=len(LET),'The letters run past Z. Split the choices by part.')
            labels=list(LET[start:start+count])
        elif matches:
            require(not g[:matches[0].start()].strip(),'Start with the first choice, for example E. 4 F. 6 G. 7 H. 28.')
            labels=[m[1].upper() for m in matches]
            require(len(set(labels))==len(labels),'Use each letter once in a list.')
            g=' '.join(g[m.end():(matches[j+1].start() if j+1<len(matches) else len(g))].strip() for j,m in enumerate(matches))
        g=re.sub(r'(?i)\byears?\b','',g)
        opts,vals=read_groups(g)[0]
        require(not labels or len(labels)==len(opts),'Use one number per choice. Use ? for a text answer.')
        groups.append((opts,vals,labels))
    require(len(groups)<=8,'Enter up to eight answer columns.')
    return groups

def quiz_matches(r,groups,target='',words=''):
    if not groups:return []
    if not target.strip() and len(groups)==1 and not getattr(r,'single_mode',False):
        opts,vals,labels=groups[0]
        if r.quiz=='sheet' and len(opts)==16 and all(isinstance(v,(int,float)) for v in vals):
            # One entry box can contain either a run of rows or a run of columns.
            def monetary(v):return v>100
            def pattern(seq):
                return all(monetary(seq[k]) for k in (0,1)) and all(abs(seq[k])<=100 for k in (2,3))
            across=all(pattern(vals[j:j+4]) for j in range(0,16,4))
            down=all(pattern(vals[j::4]) for j in range(4))
            require(across or down,'Enter the choices one column per list, starting with total assets.')
            labels=labels or list(LET[:16])
            groups=[(opts[j::4],vals[j::4],labels[j::4]) if across else (opts[j:j+4],vals[j:j+4],labels[j:j+4])
                    for j in (range(4) if across else range(0,16,4))]
        elif r.quiz in ('loan','years') and len(opts)==8:
            if (labels and labels[4]=='E') or (r.quiz=='years' and r.results[0].x in vals[:4] and any(v in vals[4:] for v in r.year_list)) or (
                    r.quiz=='loan' and len(r.results)>2 and all(isinstance(v,(int,float)) for v in vals) and min(vals[4:])>max(vals[:4])*2):
                labels=labels or list(LET[:8])
                groups=[(opts[j:j+4],vals[j:j+4],labels[j:j+4]) for j in (0,4)]
    r.matched_groups=groups
    if target.strip():
        seq=[whole(scalar(t),len(r.results))-1 for t in tokens(target)]
        require(len(seq)==len(groups),'Enter one result number per answer list.')
    else:
        seq=list(range(len(groups)))
        if len(groups)==1:
            if r.quiz=='loan' and re.search(r'balance|unpaid|owe|outstanding',words):
                require(r.results[1].name.startswith('Balance'),'Include how many payments have been made to find the balance.')
                seq=[1]
            elif r.quiz=='loan' and len(r.results)>2 and not re.search(r'amount of each|payment amount',words):
                # A single list can refer to either loan output.
                if one_match(r.results[1],r.results[1].x,None,groups[0][0]).indexes and not one_match(r.results[0],r.results[0].x,None,groups[0][0]).indexes:
                    seq=[1]
                elif groups[0][2] and groups[0][2][0]=='E':seq=[1]
            if r.quiz=='years' and not re.search('repeated|common|lcm',words):
                if re.search(r'\baw\b|annual worth|model\s+[a-z]\b',words) or (r.results[0].x not in groups[0][1] and any(n in groups[0][1] for n in r.year_list)):seq=[1]
            if r.quiz=='sheet':
                for i,pat in enumerate(('total assets','retained|common shares','current ratio|quick ratio|acid.test',r'\broe\b|return on equity|final (?:net )?income','cash','inventor')):
                    if re.search(pat,words):seq=[i];break
                if re.search(r'without.*gain|before extraordinary|exclude extraordinary',words) and len(r.results)>16:seq=[16]
                if not words:
                    possible=[k for k,z in enumerate(r.results[:4]) if one_match(z,z.x,None,groups[0][0]).indexes]
                    if hasattr(r,'roe_choice') and 3 not in possible and one_match(r.results[16],r.results[16].x,None,groups[0][0]).indexes:possible.append(3)
                    if len(possible)==1:seq=possible
                    if len(possible)>1:
                        return [Match('CHECK','Which column is this?','Type its heading in the words box or add each answer column separately.')]
    if not target.strip() and hasattr(r,'roe_choice'):
        seq=[r.roe_choice if j==3 else j for j in seq]
    out=[]
    for j,(idx,(opts,vals,labels)) in enumerate(zip(seq,groups)):
        if r.quiz=='years' and idx==1 and len(r.results)==1:
            positions=[]
            for k,n in enumerate(r.year_list):
                ids=[t for t,v in enumerate(vals) if v==n]
                name=(labels[ids[0]] if labels else 'option '+str(ids[0]+1)) if len(ids)==1 else str(n)+' years'
                positions.append('model '+LET[k]+' → '+name)
            r.chips=['Model '+LET[i] for i in range(min(len(r.year_list),3))]
            out.append(Match('CHECK','Which model does the annual worth question ask about?','Enter its name in the words box, for example “model B”. '+', '.join(positions)+'.'))
            continue
        require(idx<len(r.results),'There are more choice lists than results. Check which answers you need.')
        z=r.results[idx]
        if r.quiz=='loan' and idx==1 and not target.strip() and not z.name.startswith('Balance'):
            raise InputError('To calculate the balance, include the number of payments already made.')
        title=z.name
        if z.x is None:
            out.append(Match('CHECK',title,'This amount cannot be determined from the given inputs.'));continue
        m=one_match(z,z.x,None,opts)
        if r.quiz=='sheet' and idx in (3,16) and hasattr(r,'roe_choice'):
            other=r.results[3 if idx==16 else 16]
            why=('The marked review examples use income before the one-time gain. ' if idx==16 else 'Using the last net income line as requested. ')
            why+=f'Before the gain gives {r.results[16].x:.3f}%. Including it gives {r.results[3].x:.3f}%.'
            if not m.indexes:
                alt=one_match(other,other.x,None,opts)
                if alt.indexes:why+=' Only the other income figure matches a choice. Check the income statement and the wording.'
                out.append(Match('NO MATCH',title+'  →  '+format(z.x,'.3f')+'%',why))
                continue
            m.status='CHECK'
            title=why
        if not m.indexes:
            out.append(Match(m.status,title+'  →  '+(z.visible or z.display(z.x)),
                       'No listed amount agrees. Check the question and the copied choices.' if m.status=='NO MATCH' else 'Two choices are equally close. Check the printed values.'))
            continue
        k=m.indexes[0]
        if r.quiz=='loan' and idx<2 and not round_ok(opts[k],z.x,vals[k]):
            # A loose relative error can mean thousands of dollars on a loan.
            out.append(Match('NO MATCH',title+'  →  '+z.visible,
                'Even the nearest option differs by '+str(money(abs(z.x-vals[k])))+'. Check the stated rate and payment dates.'))
            continue
        pos='Choice '+labels[k] if labels else 'Option '+str(k+1)
        if not labels and len(groups)==1 and r.quiz not in ('sheet','projects'):
            pos+=' ('+LET[k]+' if starting at A)'
        if r.quiz=='projects' and idx==0:
            out.append(Match('CHECK' if r.alerts else 'MATCH','Project '+str(z.x),'Highest annual worth among the entered projects.',(k,)))
            continue
        printed=opts[k]
        if z.unit=='%' and '%' not in printed:printed+='%'
        if r.quiz=='years':printed+=' years'
        out.append(Match('CHECK' if r.alerts else m.status,pos+'  →  '+printed,title,(k,)))
    return out

def loan_layout(x,tagged,words):
    # Parse principal, annual rate(s), payment count, years, periods/year
    # and the payment at which the balance is requested. A product check
    # distinguishes a full schedule from unrelated lists of amounts.
    if not 3<=len(x)<=11 or min(x)<0:return
    a=x[:]
    elapsed=None
    if 0<=a[0]<=100 and a[1]>100 and 0<a[2]<100:
        elapsed=a.pop(0)
        tagged=[j-1 for j in tagged if j]
    if a[0]<=0 or (a[0]<100 and not re.search(r'loan|biweekly|fortnight',words)):return
    hinted=bool(re.search(r'loan|bi.weekly|biweekly|fortnight|every (?:two|2) weeks|unpaid balance|payments per year',words))
    p=a.pop(0)
    if not 0<=a[0]<=100 or (tagged and tagged[0]!=1):return
    apr=None
    ear=a.pop(0)/100
    freq=None
    if a and a[0]==365 and len(a)>=4 and 3 in tagged:
        freq=int(a.pop(0))
    if a and ((len(tagged)>=2 and tagged[1]==(3 if freq else 2)) or
              (not tagged and len(a)>=4 and a[0]<=50 and a[1]==a[2]*a[3] and a[3] in (12,24,26,52))):
        apr,ear=ear,a.pop(0)/100
        if 'daily' in words:freq=365
    elif 'nominal' in words or ('daily' in words and 'effective' not in words and 'ear' not in words):
        apr,ear=ear,None
        if 'daily' in words:freq=365
    if not a or any(t!=int(t) for t in a):return
    fixed=26 if re.search(r'bi.?weekly|fortnight|every (?:two|2) weeks',words) else None
    if len(a)>=3 and a[0]==a[1]*a[2] and a[2] in (2,4,12,24,26,52,365):
        n,yrs,m=a[:3]
        a=a[3:]
        if not hinted and m!=26 and not tagged:return
    elif len(a)>=2 and a[1]==26 and (hinted or a[0]>=2*26 and a[0]%26==0):
        t,m=a[:2]
        n=t if t>=m and t%m==0 and 'years' not in words else t*m
        a=a[2:]
    elif fixed:
        m=fixed
        n=a.pop(0)
        if a and n==a[0]*m:a.pop(0)
        elif n<m or ('years' in words and n<=100):n*=m
    else:return
    if n<=0 or (fixed and fixed!=m):return
    if a and a[0]==n and len(a)>1:a.pop(0)
    if len(a)>1 or (a and a[0]>n):return
    k=a[0] if a else (elapsed*m if elapsed is not None and elapsed*m<=n else None)
    if ear is None and not freq:
        raise InputError('For a nominal annual rate, add “daily” if it compounds daily or use the loan form to enter how often interest is added.')
    r=regular_loan(dict(p=p,ear=ear,apr=apr,freq=freq,m=m,n=n,k=k))
    if apr is not None and ear is not None and not freq:
        r.alerts.append('I read the first rate as nominal and the second as the effective rate to use. If the first is compounded daily, type “daily” to compare them.')
    if ear is not None and apr is None:
        r.note('I treated the rate as effective per year. If the question gives a nominal rate, open the loan form to enter its compounding frequency.')
    if k is not None and elapsed is not None and k!=elapsed*m:
        r.alerts.append('The elapsed time and payment number differ. I used the payment number for the balance.')
    return r

def statement_layout(x,words='',opts=''):
    """Verify the layout through liabilities and income identities. Allow the
    original tutorial columns, or the other two layouts used on review slides."""
    if not 22<=len(x)<=41:return
    def close(u,v):return math.isclose(u,v,rel_tol=1.e-6,abs_tol=1.01)
    x=list(x)
    if x[5]==x[2] and 0<=x[6]<=100 and len(x) in (23,24,25,26,33,34,35,36,37,38,39,40,41):
        del x[5] # same purchase age printed again for equipment
    def strip_date(row):
        while len(row)>1 and 1<=row[0]<=31 and 1900<=row[1]<=2200:del row[:2]
    q,t,age,life,sal,dep=x[:6]
    if q<=0 or t<=0 or not 0<=age<=life<=200 or not 0<=dep<=100:return
    tail=x[6:]
    strip_date(tail)
    def decode_income(row):
        if len(row)==2:return row[0],None,row[1]
        if len(row)==3:return tuple(row)
        if len(row) not in (12,13):return
        # First three columns of each pattern are sales, cost of goods,
        # gross profit. Other entries are operating, depreciation, interest,
        # expenses, pre-tax income, tax, after-tax income, gain, final income.
        for tax_index,order in [
            (3,(0,2,4,6,7,9,11,1,3,5,8,10)),
            (8,(1,3,5,0,2,4,6,7,8,9,10,11)),
            (8,(0,2,4,1,3,5,6,7,8,9,10,11)),
            (8,tuple(range(12)))]:
            v=row[:]
            if len(v)==13 and not 0<=v.pop(tax_index)<=100:continue
            sales,cogs,gross,op,d,interest,total,ebt,tax,before,gain,net=[v[j] for j in order]
            if (close(sales-cogs,gross) and close(ebt-tax,before) and close(before+gain,net)
                    and close(op+d+interest,total) and close(gross-total,ebt)):
                return sales,before,net
    def split_tables(tail):
        for count in [0,12,13,3,2]:
            rest=tail[count:]
            strip_date(rest)
            if len(rest)<14:continue
            ap,ar,notes,sec,due,pre,mort,a,b,c,d,equip,pref,known=rest[:14]
            income=tail[:count] if count else rest[14:]
            if count and len(rest)!=14:continue
            strip_date(income)
            if len(income) not in (2,3,12,13):continue
            # Printed tables align land and building with different rows.
            for land,debt,plant,long_total in ((a,b,c,d),(b,a,d,c),(a,b,d,c),(b,a,c,d)):
                if not (close(mort+debt,long_total) and plant>=sal and long_total>0):continue
                if not (ap+notes+due>0 and min(ar,sec,pre,land,equip)>=0):continue
                decoded=decode_income(income)
                if decoded:
                    return dict(ages=[age,life,sal,dep],short=[ap,notes,due],assets=[ar,sec,pre],fixed=[land,plant,equip],
                              long=long_total,shares=[pref,known],income=[decoded[0],decoded[2]],before=decoded[1])
    data=split_tables(tail)
    if not data:return
    liabilities=sum(data['short'])
    inventory=data['income'][0]/t
    quick=q-(inventory+data['assets'][2])/liabilities
    def make(current):
        r=fill_sheet(dict(data,ratios=[quick if current else q,t],current_input=current))
        r.current_input=current
        return r
    if re.search(r'common shares|given current|current ratio given',words):use_current=True
    elif re.search(r'retained earnings|given quick|given acid|acid.test ratio given',words):use_current=False
    elif re.search(r'acid.test|quick ratio',words):use_current=True
    else:use_current=False
    if not re.search(r'common shares|given current|current ratio given|retained earnings|given quick|given acid|acid.test ratio given|acid.test|quick ratio',words) and quick>=0 and opts.strip():
        # Use the answer list only to distinguish the two complete column
        # layouts. Do not solve for a missing input from an answer choice.
        values=[v for _,vals in read_groups(opts) for v in vals if isinstance(v,(int,float))]
        def support(r):
            return sum(any(distance(z.x,v)<(.009 if j==2 else .0005) for v in values) for j,z in enumerate(r.results[:3]))
        old,new=support(make(False)),support(make(True))
        if new>old and (new>=2 or len(values)<=6):use_current=True
    if use_current and quick<0:
        raise InputError('The current assets implied by the first ratio are less than inventory plus prepaid expenses. Check the first ratio and the values copied from the statement.')
    r=make(use_current)
    r.note('I read the first number as the '+('current ratio and solved for common shares.' if use_current else 'acid-test ratio and solved for retained earnings.'))
    if data['before'] is not None and len(r.results)>16 and not close(data['before'],data['income'][1]):
        r.prefer_before=not re.search(r'final (?:net )?income|including (?:the )?gain|after extraordinary|include (?:the )?gain',words)
        r.roe_choice=16 if r.prefer_before else 3
        r.chips=['Before extraordinary items','Final net income']
    return r

def compact_ranking(d):
    for start in range(min(4,len(d)-11)):
        p,a,n,q,b=d[start:start+5]
        if not isperiod(n) or n>200 or min(p,q,a,b)<=n or any(t not in (n,3,1) for t in d[:start]):continue
        rest=d[start+5:]
        if len(rest)>3 and rest[1:3]==[1,rest[0]]:rest=rest[2:]
        elif rest[:1]==[1] and len(rest)>2 and rest[1]<n:rest=rest[1:]
        if len(rest)<7:continue
        m,c,h=rest[:3]
        if not (isperiod(m) and isperiod(h) and m+h==n and c>n):continue
        rest=rest[3:]
        if rest[:2]==[m+1,n]:rest=rest[2:]
        if len(rest)<4:continue
        z,first=rest[:2]
        if min(z,first)<=n:continue
        tail=rest[2:]
        if len(tail)>=3 and math.isclose(first+tail[1],tail[0]) and tail[2]==n:tail=tail[1:]
        if len(tail)<2 or tail[1]!=n:continue
        step=tail[0]
        if tail[2:] and not all(v in (n,n-1,first,step,first+(n-1)*step) for v in tail[2:]):continue
        return [p,a,n,q,b,m,c,h,z,first,step,n]
    return d

def project_layout(x,tagged,words):
    if len(x)<7 or len(x)>107 or len(tagged)>1:return
    if len(x)>7 and (tagged==[1] or (not tagged and x[-1]<=200 and x[1]<=60)) and x[0] in range(2,27) and len(x)-2 in (x[0]*3,x[0]*4):
        x=x[1:];tagged=[0]
    if tagged and tagged[0] not in (0,len(x)-1):return
    first=tagged==[0]
    rate=x[0] if first else x[-1]
    rows=x[1:] if first else x[:-1]
    if not 0<=rate<=100:return
    for size in (4,3):
        values=rows[:]
        # Some questions state the count and a common price before the table.
        if len(values)>2 and values[0]>=2 and values[0]*size in (len(values)-1,len(values)-2) and values[0]==int(values[0]):
            count=values[0]
            if count*size==len(values)-1 or values[1]==values[2]:
                values=values[1:]
        if len(values)>=7 and len(values)%size==1 and values[0]==values[1]:
            if not all(c==values[0] for c in values[1::size]):continue
        if len(values)%size==1 and values[0]==values[1]:values=values[1:]
        if len(values)%size or not 2<=len(values)//size<=26:continue
        chunks=[values[i:i+size] for i in range(0,len(values),size)]
        if not all(p>0 and 0<n<=200 and n==int(n) and p>n and b>n and (not rest or 0<=rest[0]<=p)
                   for p,b,n,*rest in chunks):continue
        if len(chunks)<3 and not re.search(r'project|select|winner|annual worth',words):continue
        if len(chunks)<3 and re.search(r'irr|increment',words):continue
        return choose_project(dict(layout=str(size),rows=values,i=rate/100))

def resale_layout(x,tagged,words):
    if not 7<=len(x)<=12 or len(tagged)>1:return
    row=x[:]
    if tagged:
        i=row.pop(tagged[0])/100
    elif len(row)>=8 and row[2]<=row[3] and row[-1]==row[2] and row[-2]!=row[2] and 0<row[-2]<=60:
        i=row.pop(-2)/100
    elif 0<=row[-1]<=60:i=row.pop()/100
    else:return
    if len(row)>=8 and row[0]==2 and min(row[1:3])>max(row[3:5]) and row[3]==row[7]:row.pop(0)
    if len(row)>=7 and row[0]==0 and min(row[1:3])>max(row[3:5]):row.pop(0)
    if row[0]<row[1] and len(row)>6 and min(row[1:3])>row[0] and row[3]<row[1] and row[4]<row[2] and row[5]>row[3] and row[6]>row[4]:
        # A model number can precede the first cost row.
        if 0<row[0]<min(row[1:3])/10 and (row[0]>max(row[3:5]) or row[0]==0):
            row.pop(0)
    if len(row)<6:return
    p,b,na,nb,c,d=row[:6]
    if not (isperiod(na) and isperiod(nb) and na<=nb and min(p,b)>max(na,nb)
            and 0<=c<p and 0<=d<b and 0<=i<=1):return
    h=row[6] if len(row)>6 else na
    if h!=na or not all(extra in (h,nb-h) for extra in row[7:]):return
    r=equal_resale(dict(costs=[p,b],life=[na,nb],upkeep=[c,d],h=h,i=i,resale=0))
    r.note('I used the first machine’s entire life as the study period and assumed zero resale for it. If either assumption differs, use the form.')
    return r

def quiz_layout(data):
    given=data.get('given','')
    words=clean(data.get('words','')).lower()
    opts=data.get('_answers','')
    if not given.strip():return
    pieces=read_pieces(given)
    x=[p.x for p in pieces]
    tagged=[j for j,p in enumerate(pieces) if p.kind=='r']
    if min(x)<0 and len(x)<22:
        return None if opts.strip() else written_result(pieces,words)
    r=statement_layout(x,words,opts)
    if r is None and not (opts.strip() and re.search('irr|depreciation|turnover',words)):
        r=loan_layout(x,tagged,words+' '+given.lower())
    if r is None and (not opts.strip() or re.search('project|select|winner',words) or re.fullmatch(r'[A-Za-z .():?]+',opts)):
        r=project_layout(x,tagged,words)
    if r is None and (not opts.strip() or ('|' not in opts and (re.search('salvage|resale',words) or (len(x)>=8 and len(tagged)==1)))):
        tentative=resale_layout(x,tagged,words)
        if tentative and (not opts.strip() or re.search('salvage|resale',words) or option_gaps(tentative.results[0].x,'',read_groups(opts)[0])):
            r=tentative
    if r is None and not tagged and 2<=len(x)<=12 and all(isperiod(t) and t<=100 for t in x):
        model=re.search(r'\bmodel\s*([a-z])\b',words+' '+given.lower())
        match_words=bool(model or re.search(r'\blcm\b|repeated[ -]lives|service lives|common (?:study|life)|annual worth|\baw\b',words))
        if match_words or (len(x)>=3 and not words and not opts.strip() and max(x)<=50):
            r=compare_years(dict(years=x,model=model[1] if model else ''))
        elif not words and len(x)>=3 and opts.strip():
            groups=quiz_groups(opts)
            vals=groups[0][1]
            if len(set(x))>=3 and set(x).issubset(set(vals)) and math.lcm(*map(int,x)) not in vals:
                r=compare_years(dict(years=x,model=''))
            elif math.lcm(*map(int,x)) in vals and all(isinstance(z,(int,float)) and z>0 and z==int(z) for z in vals) and (
                 len(groups)>1 or (math.lcm(*map(int,x))>max(x) and sum(z in x or any(z==math.lcm(int(a),int(b)) for a,b in itertools.combinations(x,2)) for z in vals)>=2)):
                r=compare_years(dict(years=x,model=''))
    if r is None:
        return None if opts.strip() else written_result(pieces,words)
    r.single_mode=data.get('_mode')=='single'
    r.matches=quiz_matches(r,quiz_groups(opts),'',words)
    return r



def written_result(pieces,words):
    """Written answers for simple questions with no list of choices."""
    x=[a.x for a in pieces]
    rates=[j for j,z in enumerate(pieces) if z.kind=='r']
    if len(rates)>1:return
    if min(x)<0<max(x) and len(x)>=3:
        if not rates and not re.search(r'\birrs?\b|internal rate|payback',words):return
        values=[t for j,t in enumerate(x) if j not in rates]
        if not min(values)<0<max(values):return
        r=quiz_report('cash flows')
        r.note('I read the first amount as today’s payment or receipt and each following amount as the next period. Include a zero for every empty period.')
        if rates:
            i=x[rates[0]]/100
            require(i>-1,'Check the interest rate.')
            n=len(values)-1
            total=sum(a/(1+i)**k for k,a in enumerate(values))
            cash_line(r,'Present worth of all payments and receipts',total)
            cash_line(r,'Annual worth',total*AP(i,n))
            cash_line(r,'Future worth at the final date',total*FP(i,n))
            if re.search(r'\berr\b|external rate',words) or changes(values)>1:
                pr,ap=err_rates(values,i)
                if pr is not None:r.rate('Precise ERR',pr)
                if ap is not None:r.rate('Approximate ERR',ap)
        if 'irr' in words or 'internal rate' in words or not rates:
            roots=all_rates(values)
            if roots:r.add('IRR values',[100*t for t in roots],'%')
            else:r.note('There is no isolated IRR above −100%.')
        if values[0]<0:
            t=payback(values)
            if t is not None:r.add('Simple payback in periods',t)
        return r
    if len(x)!=3 or len(rates)!=1 or min(x)<0:return
    a=[v for j,v in enumerate(pieces) if j not in rates]
    a.sort(key=lambda v:(v.kind=='a',v.kind!='n',v.x))
    n,p=a[0].x,a[1].x
    if not isperiod(n) or p<=0 or (p<=n and a[1].kind!='a') or (p<=100 and a[1].kind!='a' and not words):return
    if re.search(r'geometric|bond|gradient|salvage|loan balance|depreciation|book value|simple interest|payback|\birr\b|\berr\b',words):return
    n=int(n)
    i=x[rates[0]]/100
    frequency=freq_words(words)
    if len(set(frequency))>1:return
    m=frequency[0] if frequency else 1
    if m!=1 and re.search(r'payment|deposit|repay|save',words) and not re.search(r'\b(years?|months?|periods?|payments)\b',words):
        r=quiz_report('payment timing')
        r.alerts.append('Is '+str(n)+' the number of years or the number of payments? Add “years” or “payments” to the words box and try again.')
        return r
    recurring=bool(re.search(r'payment|repay|save|deposit|sinking fund|installment',words))
    due=bool(re.search(r'beginning|first payment now|first deposit now|in advance',words))
    if m and m!=1 and recurring and not re.search(r'annual payments?|annual deposits?',words):
        j=i/m
        count=n*m if re.search(r'\byears?\b',words) else n
        detail=f'{count} {FREQUENCIES[m]} payments, with {pc(j,5)} interest per payment.'
    elif re.search(r'\bmonths?\b',words):
        j=math.expm1(math.log1p(effective(i,m))/12)
        count=n
        detail=f'{n} months using the equivalent monthly rate of {pc(j,5)}.'
    else:
        j=effective(i,m)
        count=n
        detail=f'{n} years at {pc(j,5)} effective per year, assuming {FREQUENCIES[m]} compounding.'
    r=quiz_report('written')
    first=(1+j if due else 1)
    r.note(f'I read {money(p)} as the amount. '+detail)
    def lump_today():cash_line(r,'Value today of one future amount',p*PF(j,count))
    def lump_final():cash_line(r,'Final value of one amount invested now',p*FP(j,count))
    def loan():cash_line(r,'Each payment to repay a loan',p*AP(j,count)/first)
    def saving():cash_line(r,'Each deposit to reach a savings goal',p*AF(j,count)/first)
    def stream_today():cash_line(r,'Value today of equal payments',p*PA(j,count)*first)
    def stream_final():cash_line(r,'Final value of equal payments',p*FA(j,count)*first)
    today=bool(re.search(r'\b(?:pv|pw|npv)\b|present|worth today|invest today|deposit today',words))
    later=bool(re.search(r'\b(?:fv|fw)\b|future|grow to|accumulate',words))
    if today and later:return
    if today:(stream_today if recurring and 'deposit today' not in words else lump_today)()
    elif later:(stream_final if recurring else lump_final)()
    elif re.search(r'deposit|sinking fund|save',words):saving()
    elif re.search(r'loan|payment|repay|installment',words):loan()
    else:
        r.alerts.append('Several calculations use these same numbers. Pick the description that matches what you are being asked to find.')
        for f in (lump_today,lump_final,loan,saving,stream_today,stream_final):f()
    if recurring or not (today or later):
        r.note('Payments start immediately.' if due else 'For repeated amounts I assumed the first payment comes at the end of the first period.')
    return r

# Review photos, in filename order. No answer key is used by the solver.
PHOTO_EXAMPLES=[
    ('0894  Assets and earnings', '2 4 10 30 1000000 10 15% 600000 750000 150000 1500000 1250000 500000 250000 750000 1500000 1000000 4000000 2500000 3000000 3500000 6000000 891661 1191661', '9371696 10992186 11585864 12468381 846696 1214381 1492186 2492864 1.5 2 2.5 3 9.916% 11.157% 13.252% 14.910%', 'multi'),
    ('0896  Ratio strategies', '0.85 0.65 0.21', 'debt prepaid receivables payables earnings', 'single'),
    ('0897  Missing common shares', '1.5 4 5 20 1000000 5 5% 1300000 250000 250000 250000 1450000 500000 250000 750000 1500000 1000000 5000000 3000000 3000000 1500000 6000000 792201 1092201', '11296343 12321343 13046343 14296343 1840343 2296343 3821343 4296343 0.67 0.83 1.03 1.33 8.24% 9.76% 12.65% 13.13%', 'multi'),
    ('0899  Five projects', '6% 300000 85000 6 300000 82000 7 300000 84000 8 300000 76000 9 300000 75000 10', 'A B C D E', 'single'),
    ('0901  Rank three projects', '290000 60000 20 310000 50000 10 100000 10 300000 30000 35000 5000 20 6%', 'ABC ACB BAC BCA CBA CAB ABC ACB BAC BCA CAB CBA', 'multi'),
    ('0902  Rising upkeep', '7% 275000 175000 60000 50000 5000 10% 5000 500 15 10 20000 15000', '14377 18511 21198 22741 11806 14355 18020 19196', 'multi'),
    ('0903  Resale after five years', '400000 600000 5 9 25000 35000 5 4 5%', '310511 324016 338016 352533 367573 383154', 'single'),
    ('0904  Choose a road', '5000000 8500000 250000 50000 10 40 2000000 3000000 6%', '10068759 11695667 12156429 13327917 9656333 11489667 12156429 14829674 A B', 'multi'),
    ('0905  Toll road IRR', '30 600 2.5 40 2 50', '8.487% 9.287% 10.081% 11.657% 12.442%', 'single'),
    ('0906  IRR table and winner', '25 998470 110000 1254130 130000 8% 11% 7% 8.5% 10% 11% 7.5% 7% 10% 7% 9% 7.5% 6% 12% 10.5% 9.5% 6.5% 9% 9.5%', '10% 11% 12% 13% 14% B C D E F', 'multi'),
    ('0907  Two returns', '10000 10000 -90000 0 0 70000 8%', '1.0045% 1.2016% 1.3605% 1.5213% 1.6842% 2.9835% 3.4022% 3.8314% 4.2710% 5.1820%', 'multi'),
]

QUIZ_SAMPLES=[
    ('Loan every two weeks','5000000 5.5% 7.5% 260 10 26 52','daily'),
    ('Years for several models','4 6 7','model B'),
    ('Two machines and resale','400000 600000 5 9 25000 35000 5 8%',''),
    ('Which project wins?','300000 73000 6 0 300000 76000 7 0 300000 75000 8 0 300000 70000 9 0 5%',''),
    ('Complete a balance sheet','1.5 4 10 30 1000000 5% 600000 750000 150000 1500000 1250000 500000 250000 1500000 750000 4000000 1000000 2500000 3000000 3500000 6000000 1197596','')]
def ratio_strategy(data,groups):
    """For strategy questions, the location of each action must come from
    the user. A list of letters alone says nothing about their meaning."""
    if len(groups)!=1:return
    opts,vals,labels=groups[0]
    if not 2<=len(vals)<=12 or not all(isinstance(v,str) or v is None for v in vals):return
    p=read_pieces(data.get('given',''))
    x=[v.x/(100 if v.kind=='r' else 1) for v in p]
    if len(x)==4 and x[-1] in (3,len(vals)):x=x[:3]
    if len(x)==5 and x[3:]==[len(vals),3]:x=x[:3]
    if len(x)!=3 or not (0<x[1]<=x[0]<=10 and 0<x[2]<=1):return
    words=data.get('words','').lower()
    tokens=[v.lower() if v else '?' for v in vals]
    if any(len(v)>1 and v not in ('debt','prepaid','receivables','payables','earnings','inventory','equipment','loans') for v in tokens):return
    r=quiz_report('ratio strategy')
    r.note('The three numbers are the current, quick and equity ratios. I am using the question’s assumption that only the named accounts and their totals change.')
    effect='Selling unused equipment at book value and using the proceeds to pay accounts payable reduces current liabilities and total assets. Current assets, quick assets and equity stay the same, so all three ratios rise.'
    if words and len(words.split())==len(opts) and 'payables' in words.split():
        tokens=words.split()
    # Signs of changes to current assets, quick assets, current debt,
    # total assets and equity. Named changes only, as on the course sheet.
    effects={'debt':(0,0,0,0,0),'prepaid':(-1,0,0,-1,0),
             'receivables':(-1,-1,0,-1,0),'payables':(0,0,-1,-1,0),
             'earnings':(0,0,0,0,1),'inventory':(-1,0,0,-1,0)}
    valid=[]
    for j,term in enumerate(tokens):
        if term not in effects:continue
        ca,qa,cl,ta,eq=effects[term]
        if ca>x[0]*cl and qa>x[1]*cl and eq>x[2]*ta:valid.append(j)
    if len(valid)==1:
        idx=valid[0]
        r.matches=[Match('CHECK','Choice '+labels[idx]+'  →  sell equipment and pay accounts payable',
                         'Check that this choice uses the sale proceeds to pay the bill. Paying from existing cash has a different effect. '+effect,(idx,))]
    else:
        r.matches=[Match('CHECK','Which option sells equipment to pay accounts payable?',
                         'The numbers cannot identify a letter. In box 2 use a word for each choice in printed order. Use payables only for selling equipment and paying the bill with the proceeds. Use ? for other choices if you are unsure.')]
        r.note(effect)
    return r

def exam_groups(raw):
    """Preserve printed letters for both general and specialised models."""
    groups=quiz_groups(raw)
    return [(opts,vals,labels or list(LET[:len(opts)])) for opts,vals,labels in groups]

def exam_summary(r,groups,single):
    if not groups:return r
    r.exam_lines=[]
    r.selections=[]
    split=len(groups)>1
    r.extra=[(tag,msg) for tag,msg in r.extra if not msg.startswith('Letters start at A within')]
    if single and (split or sum(len(m.indexes) for m in r.matches)>1):
        detail='One answer is allowed. '
        if split:detail+='Enter only the choices for the part you are answering, or switch to Multiple select.'
        else:detail+='More than one result fits. Check which result is requested. If the question says to select all that apply, switch to Multiple select.'
        r.extra[:0]=[('body',m.why) for m in r.matches if m.indexes]
        r.matches=[Match('CHECK','I could not narrow it to one answer',detail)]
        r.root_note='';r.picks=[];r.chips=[]
        return r
    def relabel(text,letters):
        return re.sub(r'\b([A-Z])(?=\s+→)',lambda m:letters[LET.index(m[1])] if LET.index(m[1])<len(letters) else m[1],text)
    for j,m in enumerate(r.matches):
        k=j if split else 0
        if k>=len(groups):continue
        opts,vals,letters=groups[k]
        if not m.indexes:
            if not hasattr(r,'quiz'):m.why=relabel(m.why,letters)
            continue
        if len(m.indexes)!=1 or m.indexes[0]>=len(letters):continue
        idx=m.indexes[0]
        label=letters[idx]
        prefix=('Part '+str(k+1)+'   •   ') if split else ''
        if getattr(r,'quiz',None)=='projects':
            value='Project '+str(opts[idx])
        else:
            value=m.headline.split('→',1)[1].strip() if '→' in m.headline else opts[idx]
        m.headline=prefix+'Choice '+label+'  →  '+value
        r.selections.append((k,label))
    if not split and not hasattr(r,'quiz'):
        r.extra=[(tag,relabel(msg,groups[0][2]) if tag=='label' else msg) for tag,msg in r.extra]
    for _,choice in getattr(r,'picks',[]):
        exam_summary(choice,groups,True)
    if r.selections:
        incomplete=any(not m.indexes for m in r.matches)
        verify=any(m.status=='CHECK' for m in r.matches)
        if split:
            shown='    ·    '.join('Part '+str(k+1)+'   '+letter for k,letter in r.selections)
        else:shown=' + '.join(letter for k,letter in r.selections)
        if incomplete:label='PARTIAL RESULT'
        elif verify:label='CHECK THE ASSUMPTIONS'
        elif single:label='MULTIPLE CHOICE'
        elif split:label='ONE ANSWER PER PART'
        elif len(r.selections)>1:label='MATCHES FROM THE SAME CALCULATION'
        else:label='ONE MATCH FOUND'
        r.exam_lines=[('head',label),('warn' if incomplete or verify else 'ok',shown)]
        if incomplete:r.exam_lines.append(('body','Only the parts listed above have a match. Check the other parts below.'))
        elif not single and not split and len(r.selections)==1:
            r.exam_lines.append(('body','This is the only match I found. If the question asks for another quantity, check its wording below or add the next list of choices.'))
        if split and any(group[2][0]=='A' for group in groups[1:]):
            r.exam_lines.append(('muted','Letters restart at A for each unlabelled row. If the next part starts at E, enter E. before its first choice, or use the values shown below.'))
    if any('?' in opts for opts,_,_ in groups):
        r.exam_lines.append(('warn','I skipped each ? and kept its place in the list. Read those choices yourself before deciding.'))
    return r

def auto_solve(data):
    raw=data.get('_answers','')
    require(len(raw)<8000 and len(data.get('given',''))<12000,'Enter one question at a time.')
    if not raw.strip():return _solve_core(data)
    single=data.get('_mode')=='single'
    groups=exam_groups(raw)
    strategy=ratio_strategy(data,groups)
    if strategy:return exam_summary(strategy,groups,single)
    # Two complete ranking lists in a single row normally ask for two
    # different orders, even when the second list is shuffled.
    if not single and len(groups)==1:
        opts,vals,letters=groups[0]
        n=len(vals)//2
        if (n>=3 and len(vals)==2*n and all(isinstance(z,str) and len(z)>=3 for z in vals)
            and len(set(vals[:n]))==n and set(vals[:n])==set(vals[n:])):
            groups=[(opts[:n],vals[:n],letters[:n]),(opts[n:],vals[n:],letters[n:])]
            raw=' | '.join(' '.join(o) for o,_,_ in groups)
    if single and len(groups)>1:
        return exam_summary(quiz_report('one'),groups,True)
    # The specialised quiz layouts read the letter labels directly. For a
    # regular search the parsed tokens also accept parenthesised labels.
    r=_solve_core(dict(data,_answers=raw),groups)
    if hasattr(r,'matched_groups') and len(r.matched_groups)!=len(groups):
        groups=[(opts,vals,labels or list(LET[:len(opts)])) for opts,vals,labels in r.matched_groups]
    return exam_summary(r,groups,single)

def _solve_core(data,groups=None):
    require(len(data.get('given',''))<12000 and len(data.get('_answers',''))<8000,'Please enter one problem at a time.')
    specific=quiz_layout(data)
    if specific is not None:return specific
    raw=' | '.join(' '.join(opts) for opts,_,_ in groups) if groups else data.get('_answers','')
    s=MainCalculator(data.get('given',''),raw,data.get('words',''))
    s.multi=data.get('_mode','multi')=='multi'
    s.run_models()
    if not s.top or min(h.score for h in s.top.values())>1.6: s.deeper()
    r=s.output()
    def singular(txt):
        txt=re.sub(r'(?<![.\d,])1 periods\b','1 period',txt)
        return re.sub(r'(?<![.\d,])1 years\b','1 year',txt)
    for report in [r]+[a for _,a in r.picks]:
        report.extra=[(tag,singular(msg)) for tag,msg in report.extra]
    return r

# The same input validation, calculations and output are used in both interfaces.
def example_values(c,q=None):
    preset=q.preset if q else {}
    values={}
    for f in c.fields:
        val=str(preset.get(f.key,f.default))
        if f.kind=='choice':
            val=next((x for x in f.opts if x.startswith(val)),f.opts[0])
        values[f.key]=val
    values.update(_answers=getattr(c,'options',''),_target=getattr(c,'target',''),_cont=False)
    return values

def blanks(c):
    return {**{f.key:f.opts[0] if f.kind=='choice' else '' for f in c.fields},'_answers':'','_target':'','_cont':False}

def active_keys(c,data):
    if not c.active: return {f.key for f in c.fields}
    return c.active(data)|{f.key for f in c.fields if f.kind=='choice'}

def read_values(c,data):
    active=active_keys(c,data)
    v={'_cont':data.get('_cont',False)}
    for f in c.fields:
        key=f.key
        s=clean(data.get(key,''))
        if key not in active:
            v[key]=[] if f.kind in ('list','plist') else 0.
            continue
        if f.kind=='choice':
            require(s in f.opts or data[key] in f.opts,'Choose a value for '+f.label)
            v[key]=data[key]
            continue
        if not s:
            require(getattr(f,'optional',False),'Enter '+f.label+'.')
            v[key]=[] if f.kind in ('list','plist') else '' if f.kind=='raw' else None
            continue
        try:
            if f.kind=='raw': val=s
            elif f.kind=='list': val=series(s)
            elif f.kind=='plist': val=[x/100 for x in series(s)]
            elif f.kind=='pct': val=scalar(s)/100
            else: val=scalar(s)
        except (ValueError,TypeError,ArithmeticError,InputError,SyntaxError,RecursionError) as ex:
            raise InputError(f'{f.label} — {ex if isinstance(ex,InputError) else "check the number or expression. Use spaces between list values."}') from ex
        if f.kind=='pct' and key in ('i','r','ie','g','mr'):
            require(val>-1,'Use a rate above −100% for '+f.label+'.')
        if f.kind in ('list','plist') and not val: raise InputError('Please enter numbers for '+f.label+'.')
        if c in CALCS and key in ('N','N1','N2','Nq','Nw','Np','Nmax','upto','T','m','k','n','yrs','W','ws','we','de','ds') and isinstance(val,float):
            require(abs(val)<=100000,'Check the period count for '+f.label+'.')
            if key in ('N','Nw') and c.fn in (c_dep,c_nsann,c_amanda,c_loan): whole(val,10000)
            if key in ('upto','T') and c.fn in (c_cfd,c_uneven,c_netsum): whole(val,2000,0)
            if key=='m': whole(val,100000)
            if key in ('N','N1','N2') and c.fn is not c_single: require(val>0,'Enter a positive period count.')
            if key=='Nmax': whole(val,600)
        v[key]=val
    return v

def amount_from_output(o):
    if isinstance(o.value,Shown): return o.value.raw
    s=str(o.value).strip()
    if not re.fullmatch(r'[-+]?\$?[0-9,]+(?:\.\d+)?%?',s): return None
    return parse_num(s)

def classic(c,v,swap):
    r=Report()
    def run(mode):
        TBL[0],MISS[0]=mode,False
        try: return c.fn(v),MISS[0]
        finally: TBL[0],MISS[0]=False,False
    eq,_=run(False)
    alt=None
    if not c.notable:
        try:
            alt,miss=run(True)
            if miss: r.note('Some factors are absent from the printed tables. Their equation values are used in the table estimate.')
        except (ArithmeticError,ValueError,InputError,TypeError): alt=None
    if alt and swap: eq,alt=alt,eq
    other='equation' if swap else 'table'
    order=sorted(range(len(eq[0])),key=lambda j:eq[0][j].style!='key')
    for j in order:
        o=eq[0][j]
        x=amount_from_output(o)
        if x is None or o.style in ('head','note'):
            r.extra.append(({'head':'head','note':'muted'}.get(o.style,'body'),str(o.label)+('   '+str(o.value) if o.value else '')))
            continue
        y=None
        if alt and j<len(alt[0]) and alt[0][j].label==o.label:
            y=amount_from_output(alt[0][j])
            if y==x or str(alt[0][j].value)==str(o.value): y=None
        r.add(o.label,x,'%' if '%' in o.value else '',y,other)
        r.results[-1].visible=o.value
        if swap and alt: r.results[-1].table_label='equation'
    if eq[1]: r.headers,r.rows=eq[1]
    if c.fn is c_cheat:
        r.extra.extend([('head','Final formulas'),
            ('body','IRR sets net PW to zero. Non-simple flows can have multiple roots. Precise ERR grows positive balances at MARR and negative ones at the unknown rate. Approximate ERR grows each flow separately.'),
            ('body','Current = CA / CL. Quick = (CA − inventory − prepaid) / CL. Equity = assets − debt. Equity ratio = equity / assets. Inventory turnover = sales / inventory. ROA and ROE use after-tax income.'),
            ('body','Economic life minimizes capital recovery plus annualized O&M. Use today’s market value for the defender. Block cost = (Cp + Cf × M(t))/t.')])
    if len(eq)>2: r.diagram=eq[2]
    if c.formula: r.note(c.formula)
    if swap and alt: r.notes.insert(0,'Table factors are displayed first. Ctrl+T restores equations first.')
    if c.note and all(v.get(k)==x for k,x in read_values(c,example_values(c)).items()):
        r.extra.append(('muted',c.note))
    return r

def calculate(c,data,swap=False):
    if c is AUTO: return auto_solve(data)
    v=read_values(c,data)
    opts=data.get('_answers','')
    if c is LOOSE:
        try: return broad(v,opts)
        finally: TBL[0],MISS[0]=False,False
    r=c.fn(v) if c in TOPICS or getattr(c,"specific",False) else classic(c,v,swap)
    try:
        if hasattr(r,'quiz'):
            r.matches=quiz_matches(r,quiz_groups(opts),data.get('_target',''))
        else:r.matches=guided_matches(r,opts,data.get('_target',''))
    except (InputError,ValueError,ArithmeticError,TypeError,SyntaxError,RecursionError) as e:
        reason=str(e) if isinstance(e,InputError) else 'Use spaces between choices. Rates use percent units. Enter ? for a skipped option.'
        r.matches=[Match('CHECK','Check choices or result numbers',reason)]
    return r

def display_error(e):
    if isinstance(e,InputError): return str(e)
    if isinstance(e,OverflowError): return 'Too large to calculate. Check the rates, amounts and number of periods.'
    if isinstance(e,ZeroDivisionError): return 'Division by zero. Check the denominator, rate and number of periods.'
    if isinstance(e,(SyntaxError,ValueError,TypeError,RecursionError)): return 'Check your input. Separate numbers with spaces and keep arithmetic together, e.g. 6/12.'
    return 'Calculation issue: '+type(e).__name__+' — '+str(e)

def lines(r,q=None):
    yield from getattr(r,'exam_lines',[])
    for warning in getattr(r,'alerts',[]): yield ('warn',warning)
    if getattr(r,'root_note',''):
        yield ('head','MULTIPLE IRRs')
        yield ('body',r.root_note)
    for z in getattr(r,'matches',[]):
        yield ('ok' if z.status=='MATCH' else 'hint' if z.status=='BEST FIT' else 'warn',z.status+'     '+z.headline)
        yield ('body',z.why)
    if r.results: yield ('head','CALCULATED VALUES' if hasattr(r,'quiz') else 'RESULTS   /   use the numbers below to target a choice group')
    for j,z in enumerate(r.results,1):
        yield ('label',f'{j}    {z.name}')
        main=z.visible or z.display(z.x)
        if z.unit=='ratio' and z.x is not None: main+=f'    ({pc(z.x,4)})'
        yield ('value',main)
        if z.table is not None and z.x!=z.table:
            yield ('muted',z.table_label.capitalize()+'   '+z.display(z.table))
    if r.notes: yield ('head','METHOD & ASSUMPTIONS')
    for line in r.notes: yield ('body',line)
    yield from r.extra
    if q:
        yield ('head',q.group.upper()+'    '+q.label)
        yield ('body',q.text)
        if q.tip: yield ('body',q.tip)
        if q.check: yield ('muted','Original preset only • '+q.check.replace('Solve with: TABLES','Table first'))

def as_rows(r):
    return [[fmt(a) for a in row] for row in [r.headers]+list(r.rows)] if r.headers else []

def text_table(r):
    data=as_rows(r)
    if not data: return []
    widths=[max(len(cell) for cell in col) for col in zip(*data)]
    return ['   '.join(a.rjust(w) for a,w in zip(row,widths)) for row in data]

GUIDE=START+[
 ('head','CHOOSING A CALCULATOR'),
 ('body','Press Ctrl+F and type a word from the question, such as resale, loan or payback. Read the first sentence on the form. Click Example to see the inputs and answers together.'),
 ('body','PM1 through PM99 follow the Post Midterm sheet. A1 through A12 and B1, B3 through B14 follow the photo sets. For example, search PM39 for rent versus buy, or A3 for a diagram with changing rates. Each example assumes the timing and structure shown.'),
 ('body','For a specific calculator, enter only what the labelled boxes ask for. MARR means the minimum return required. PW is the value today, AW is an equivalent yearly amount and IRR is a rate where you break even. Use Table for a full schedule.'),

 ('head','IF SEVERAL ANSWERS FIT'),
 ('body','Click the wording from the last sentence. A goal means saving toward a future amount. A loan means repaying money borrowed today. If the choices differ by timing, check for monthly, quarterly or first payment now.'),
 ('body','If a question mentions the same $500 purchase twice, type 500 once. If you actually spend $500 twice, include both payments. Use the same units as the answers. For example, if all choices are in millions, type 135 for $135 million.'),
 ('body','For a triangular IRR table, give the life, A cost and annual benefit, B cost and annual benefit and MARR. Then enter rows C onward, overall rate followed by the rates against A, B and so on. For other layouts use Calculators.'),
 ('head','CALCULATORS   /   WHEN YOU KNOW THE TOPIC'),
 ('body','Open Calculators to search by a word on the page. Each has an Example and its own input hints. The Advanced Calculator has separate boxes for rates, dollar amounts and counts.'),
 ('head','WHAT TO TYPE'),
 ('body','Keep the number of years, even if it is written as a word. For example, “five years” means you should type 5. Leave out calendar dates and numbers that only identify a product, such as the 200 in Model 200.'),
 ('body','In a calculator rate field, 8 means 8% and 6/12 means 0.5%. Use one unit throughout. For example, if the choices are in millions, enter 135 for $135 million. Use spaces between values. Prefer 500000 over 500,000.'),
 ('body','When a box asks how much something costs, enter its price as a positive number. When you are listing money by year, show money you spent with a minus sign. If you pay $1,000 today and receive $300 each year for three years, the list is -1000 300 300 300.'),
 ('head','OPTIONAL MATCHING IN THE CALCULATORS'),
 ('body','Enter choices in printed order, e.g. 5 7 9 11. Keep negative signs. Use ? to hold a place for text such as “none”. The program never infers that a skipped option is correct. Enter ratios as decimals or mark them with %, e.g. .5 or 50%.'),
 ('body','Each group starts at A. Separate independent groups with |. A blank result field maps groups to results 1, 2, 3 in order. To match only result 2, type 2 in Result numbers. To match 3 then 1, enter 3 1.'),
 ('body','If several IRRs are requested, use Q2 and one group of choices. For rankings in Q4, type each order as a word like CAB. Use the high-to-low or short-to-long direction shown. In Q8, use project letters, e.g. C D E F.'),
 ('head','READ THE RECOMMENDATION'),
 ('body','MATCH means a close numeric or exact text match to the chosen output. Verify its label and units. CHECK means ambiguity, weak rounding, or an input issue. NO MATCH means leave it unresolved and check inputs. BEST FIT is a formula guess only.'),
 ('body','Guided matching compares signed values with a 0.5% relative window. Coarse rounding up to 2.5% is flagged. Close rivals and conflicting table or interpolation choices trigger CHECK. The program never assigns a probability.'),
 ('body','Table estimates round factors to five decimal places below 1 and five significant figures otherwise. The rate and period grid follows Appendix A. Hand interpolation or intermediate rounding may differ. Equation results are the default.'),
 ('head','PRACTICE SHORTCUTS'),
 ('body','Q1 ratios  •  Q2 IRRs  •  Q3 unequal lives  •  Q4 ranking  •  Q5 perpetual rework  •  Q6 known PW  •  Q7 ERR  •  Q8 incremental IRR. Select a topic and press Example for the supplied numbers. Clear it before your next problem.'),
 ('body','For other questions use search, e.g. WACC, maintenance, budget, book value, bond or Bass. Assignment and quiz presets open with their original examples.'),
 ('head','KEYBOARD'),
 ('body','Ctrl+0 Main Calculator, Ctrl+F search, Enter open top result or calculate, Tab next input, Shift+Tab previous, Ctrl+L clear, Ctrl+R example, Ctrl+D theme, Ctrl+T table first on legacy screens, Ctrl+K continuous where available. F1 guide. Esc back to search.'),
 ('muted','This is an offline formula tool. It does not read prose or decide conceptual questions. Use only where the course permits this kind of script.')
]

# Keep previous calculator IDs stable for the Main Calculator's shortcut buttons.
ITEMS=[(LOOSE,None)]+[(c,None) for c in TOPICS if c.fn not in QUIZ_FORMS]+[(c,None) for c in CALCS]+[(q.calc,q) for q in QUESTIONS]+[(c,None) for c in TOPICS if c.fn in QUIZ_FORMS]+[(AUTO,None)]
HOME=len(ITEMS)-1

# Specific calculators. The embedded data contains only labels, sample values,
# result layouts and parsed arithmetic from the two sets of workbook problems.
# The interpreter accepts a fixed set of operations, never executable input.
def _wb_factor(i,n):
    return -math.expm1(-n*math.log1p(i))/i if i else n

def _wb_rate(n,payment,present,future=0,due=0,guess=.1):
    if n<=0 or not (payment or present or future): raise ValueError
    def balance(i):
        return present+payment*(1+i*due)*_wb_factor(i,n)+future*math.exp(-n*math.log1p(i))
    if not balance(0): return 0.
    x=guess
    for _ in range(60):
        if x<=-1: break
        y=balance(x)
        h=1e-7*max(1,abs(x))
        slope=(balance(x+h)-y)/h
        if not slope: break
        z=x-y/slope
        if abs(z-x)<1e-12 and z>-1 and abs(balance(z))<1e-7*max(1,abs(present),abs(payment),abs(future)): return z
        x=z
    # When Newton's method overshoots, bracket the ordinary loan root.
    lo,hi=-.5,1.
    for _ in range(35):
        if balance(lo)*balance(hi)<=0: break
        if balance(0)*balance(lo)>0 and abs(balance(lo))>abs(balance(0)):hi*=2
        else:lo=(lo-1)/2
    else: raise ValueError
    for _ in range(95):
        mid=(lo+hi)/2
        if balance(mid)*balance(lo)>0:lo=mid
        else:hi=mid
    return (lo+hi)/2

def _wb_eval(graph,inputs):
    import operator,statistics
    cache=dict(inputs)
    functions={'+':operator.add,'-':operator.sub,'*':operator.mul,'/':operator.truediv,
        '^':math.pow,'neg':operator.neg,'pos':operator.pos,'=':operator.eq,'<>':operator.ne,
        '<':operator.lt,'>':operator.gt,'<=':operator.le,'>=':operator.ge,'ABS':abs,
        'SQRT':math.sqrt,'LN':math.log,'INT':math.floor,'NOT':operator.not_,
        'SIGN':lambda x:(x>0)-(x<0),'ISTEXT':lambda x:isinstance(x,str),
        'RATE':_wb_rate,'TEXT':lambda x,f:format(x,'.2f'),'&':lambda a,b:str(a)+(format(b,'.15g') if isinstance(b,float) else str(b))}
    def cell(key):
        if key not in cache:
            x=evaluate(graph[key])
            if isinstance(x,float) and not math.isfinite(x): raise ValueError
            cache[key]=x
        return cache[key]
    def evaluate(expr):
        if isinstance(expr,str):return cell(expr)
        if not isinstance(expr,list):return expr
        op,*args=expr
        if op=='lit':return args[0]
        if op=='IF':return evaluate(args[1] if evaluate(args[0]) else args[2])
        if op=='IFERROR':
            try:return evaluate(args[0])
            except (ArithmeticError,ValueError,TypeError,IndexError):return evaluate(args[1])
        if op=='array':return [cell(k) for k in args[1:]]
        if op=='AND':return all(evaluate(x) for x in args)
        if op=='OR':return any(evaluate(x) for x in args)
        vals=[evaluate(x) for x in args]
        if op in functions:return functions[op](*vals)
        if op in ('SUM','MIN','MAX','MEDIAN','AVERAGE','LCM'):
            numbers=[x for v in vals for x in (v if isinstance(v,list) else [v]) if isinstance(x,(int,float))]
            if op=='LCM':return math.lcm(*(int(x) for x in numbers))
            return {'SUM':sum,'MAX':max,'MIN':min,'AVERAGE':statistics.mean,'MEDIAN':statistics.median}[op](numbers)
        if op=='CHOOSE':
            if not 1<=vals[0]<len(vals):raise ValueError
            return vals[int(vals[0])]
        if op=='INDEX':
            width=args[0][1]
            row=int(vals[1])
            col=int(vals[2]) if len(vals)>2 else 1
            if row<1 or not 1<=col<=width:raise ValueError
            return vals[0][(row-1)*width+col-1]
        if op=='MATCH':return vals[1].index(vals[0])+1
        if op=='COUNTIF':return sum(v<float(vals[1][1:]) for v in vals[0])
        if op in ('ROUND','ROUNDUP'):
            a,b=vals
            scale=10.**b
            v=abs(a)*scale
            return math.copysign((math.ceil(v) if op=='ROUNDUP' else math.floor(v+.5))/scale,a)
        if op=='NORMDIST':
            x,mean,sd,cdf=vals
            if sd<=0:raise ValueError
            z=(x-mean)/sd
            return .5*math.erfc(-z/math.sqrt(2)) if cdf else math.exp(-z*z/2)/(sd*math.sqrt(2*math.pi))
        if op=='IRR':
            roots=all_rates(vals[0])
            guess=vals[1] if len(vals)>1 else .1
            return min(roots,key=lambda x:abs(x-guess))
        if op=='NPV':
            cf=[x for v in vals[1:] for x in (v if isinstance(v,list) else [v]) if isinstance(x,(int,float))]
            return sum(x/(1+vals[0])**t for t,x in enumerate(cf,1))
        i,n,x,y,due=(vals+[0,0])[:5]
        if op=='NPER':
            pay=n*(1+i*due)
            return math.log((pay-i*y)/(pay+i*x))/math.log1p(i) if i else -(x+y)/pay
        a=_wb_factor(i,n)*(1+i*due)
        if op=='PMT':return -(x+y/(1+i)**n)/a
        if op=='PV':return -x*a-y/(1+i)**n
        if op=='FV':return -(y+x*a)*(1+i)**n
        raise ValueError(op)
    return cell

def _specific(cat,title,cue,fields,fn,kw=''):
    c=Calc(cat,title,'Use this when '+cue,fields,fn,kw=kw,notable=True)
    c.specific=True
    return c

def _wb_group(code):
    if code[0]!='P':return 'Exam photos • Set '+code[0]
    n=int(code[2:])
    for end,name in [(12,'Projects and returns'),(22,'Accounts and comparisons'),(29,'Practice exam'),
                     (45,'Compare costs'),(51,'Payback'),(67,'Rates of return'),(75,'Multiple returns and ERR'),
                     (88,'Financial statements'),(92,'Demand forecasts'),(99,'Replacement and repairs')]:
        if n<=end:return 'Post-midterm • '+name

def _wb_make(spec,title,cue):
    code,source,inputs,outputs,tables,graph=spec
    fields=[]
    groups={}
    hints={'C1799':'Choose 1 to 4 for a curve or 5 for the leaf blower.',
           'C66':'Enter a whole number from 0 to 8.','C1894':'This past cost is excluded from the replacement decision.'}
    for key,name,x,pct,hint in inputs:
        if '·' in name and code in ('A3','PM63','PM64','PM70','PM93'):
            prefix,series_name=name.split(' · ',1)
            groups.setdefault(series_name,[]).append((key,x,pct))
            continue
        if x<0 and '·' not in name:hint='Enter this payment with a minus sign, as in '+format(x,'.10g')+'.'
        if code=='B12' and key=='C377':hint='Deposits start in the first period each year. Skip the remaining periods.'
        label=name+(' (%)' if pct and '%' not in name else '')
        if code=='A3' or code in ('PM91','PM94'):hint=hints.get(key,hint)
        if hint in ('Enter as a percent.','Dollar amount.','Whole units.','Annual rate.','Enter as a percentage.'):hint=''
        if hint and (re.search(r'\d',hint) and not re.search('0=|0 =|1 to|0 to|1 for|1,|1 installed|1 to 4|0 price',hint)):
            hint='Example only • '+hint
        fields.append(fld(key,label,format(x*100 if pct else x,'.13g'),'pct' if pct else 'num',hint))
    packed={}
    for name,row in groups.items():
        keys,xs,percs=zip(*row)
        key='seq'+keys[0]
        packed[key]=keys
        pct=percs[0]
        first=1 if code=='PM93' else 0
        expl='Use spaces. Start at year 1.' if first else 'Start with today. Type 0 for a gap and put a minus sign before money you pay.'
        if pct:expl='The first rate applies from period 0 to 1. Enter 5 for 5%.'
        fields.append(fld(key,name+(' (%)' if pct else '')+' • '+str(len(row))+' numbers',
                    ' '.join(format(x*100 if pct else x,'.13g') for x in xs),'plist' if pct else 'list',expl))
    def solve(v):
        values=dict(v)
        for key,keys in packed.items():
            require(len(v[key])==len(keys),'Enter exactly '+str(len(keys))+' numbers for '+next(f.label for f in fields if f.key==key)+'.')
            values.update(zip(keys,v[key]))
        for key,name,x,pct,hint in inputs:
            if name=='Candidate count':whole(values[key],20)
            if name=='Scenario number':whole(values[key],5)
            if name=='Target period':whole(values[key],8,0)
            if name in ('Mean life','Std deviation','First interval','Step') and code in ('PM97','PM98','PM99'):
                require(values[key]>0,name+' must be positive.')
            if '0=' in name or '0=' in hint or name.startswith(('Apply strategy','Include install')):
                require(values[key] in (0,1),'Enter 0 or 1 for '+name+'.')
        if code=='B12':
            freq=whole(values['C375'],365)
            active=whole(values['C377'],freq)
            rate=values['C374']/freq
            require(rate>-1,'Check the rate per deposit period.')
            growth=(1+rate)**freq-1
            amount=values['C376']*_wb_factor(rate,active)*(1+rate)**active
            annual=amount*(1+rate)**(freq-active)
            balance=annual*_wb_factor(growth,values['C378'])*(1+growth)**values['C378']
            fund=balance*(1+growth)**values['C379']
            values.update(G376=amount,G377=annual,G378=balance,G379=fund,G380=fund/_wb_factor(rate,values['C380']))
        cell=_wb_eval(graph,values)
        r=Report()
        failed=[]
        def read(key):
            try:return cell(key)
            except (ArithmeticError,TypeError,ValueError,IndexError):
                failed.append(key)
                return 'Unavailable'
        for key,name,pct,main in sorted(outputs,key=lambda x:(not x[3],code=='B14' and x[0]!='G417')):
            x=read(key)
            if x=='':continue
            if code=='PM11' and x=='n.a.':x='This method does not apply to this pattern of payments.'
            if code=='B14' and key=='G417':name='Combined present worth of all three sources'
            if code=='B12':
                name={'G376':'Fund after the active deposits in one year','G378':'Fund when deposits stop','G379':'Fund when withdrawals begin'}.get(key,name)
            if code=='B11':name=name.replace('at end of year 15','after the last deposit').replace('for 15 growing','for growing')
            if code=='B13':name=name.replace('20-year recovery','the recovery period')
            if code=='A10':name=name.replace('at year 10','at the end of the deposits')
            if isinstance(x,str):
                r.add(name,None)
                r.results[-1].visible=x
            elif pct:r.rate(name,x)
            else:r.add(name,x)
        if tables:
            headers,rows=tables[0]
            used=[j for j,h in enumerate(headers) if h and any(row[j] for row in rows)]
            def show(k):
                if not k:return ''
                x=read(k.rstrip('%'))
                if isinstance(x,str):return x
                return fmt(100*x)+'%' if k.endswith('%') else fmt(x)
            lines=[]
            for hdr,block in tables:
                if lines:lines.append([hdr[j] for j in used])
                for row in block:
                    vals=[show(row[j]) for j in used]
                    if any(vals):lines.append(vals)
            r.tab([headers[j] for j in used],lines)
        if code=='PM9':r.note('The workbook showed a rate error for B minus A. This screen solves for the rate using the extra cost and yearly savings.')
        if code in ('PM97','PM98','PM99','PM91','PM93','PM94','PM95'):
            r.note('The best result is limited to the periods tested. Open Table to see the full range.')
        if failed or (code!='PM11' and any(z.visible=='n.a.' for z in r.results)):
            r.alerts=['Some values could not be calculated. Check the rates, payment signs and timing before using the results.']
        return r
    aliases=' '.join(n for _,n,*_ in inputs+outputs)
    return _specific(_wb_group(code),code+' • '+title,cue,fields,solve,'workbook '+source+' '+aliases)

def _refinance(v):
    p,i,j=v['principal'],v['old'],v['new']
    n,m=whole(v['term'],100000),whole(v['remaining'],100000)
    k=whole(v['paid'],n-1,0)
    require(p>0 and min(i,j)>-1,'Use a positive loan and rates above −100%.')
    a=p/_wb_factor(i,n)
    balance=a*_wb_factor(i,n-k)
    b=balance/_wb_factor(j,m)
    r=Report()
    r.add('New payment',b)
    r.add('Still owed immediately after payment '+str(k),balance)
    r.add('Original payment',a)
    r.add('Change per payment if the payment frequency stays the same',b-a)
    r.add('Total interest over the new term',b*m-balance)
    return r

def _simple_rate(v):
    require(v['start']>0 and v['term']>0,'Enter a positive starting amount and length of time.')
    r=Report()
    r.rate('Simple interest rate per period',(v['end']/v['start']-1)/v['term'])
    r.add('Total interest',v['end']-v['start'])
    return r

def _forever(v):
    require(v['i']>0,'A continuing withdrawal requires a positive rate.')
    r=Report()
    r.add('Payment at the end of each period',v['fund']*v['i'])
    return r

def _payment_count(v):
    p,a,i=v['amount'],v['payment'],v['i']
    require(p>0 and a>0 and i>-1,'Enter positive amounts and a rate above −100%.')
    require(a>p*i,'The payment does not cover more than the interest. The loan will never be paid off.')
    n=-math.log1p(-p*i/a)/math.log1p(i) if i else p/a
    k=max(1,math.ceil(n-1e-10))
    r=Report()
    r.add('Number of payments including the last one',k)
    r.add('Time from the annuity formula, before rounding',n)
    r.add('Last payment',a*_wb_factor(i,n-k+1)*(1+i))
    return r

def _flow_sheet(v):
    flows,rates,t,i=v['amounts'],v['rates'],v['time'],v['fixed']
    require(2<=len(flows)<=101,'Use 2 to 101 amounts, starting with today.')
    t=whole(t,len(flows)-1,0)
    if len(rates)==1:rates=rates*(len(flows)-1)
    require(len(rates)==len(flows)-1,'Use one rate for each gap between arrows, or a single rate for all gaps.')
    require(min(rates+[i])>-1,'All rates must be above −100%.')
    growth=[1.]
    for rate in rates:growth.append(growth[-1]*(1+rate))
    shifted=[x*growth[t]/g for x,g in zip(flows,growth)]
    r=Report()
    r.add('Total at period '+str(t)+' using the rates between arrows',math.fsum(shifted))
    r.add('Value today at the single comparison rate',math.fsum(x/(1+i)**n for n,x in enumerate(flows)))
    r.add('Break-even rates for the original amounts (IRR)',[100*x for x in all_rates(flows)],'%')
    r.tab(['Period','Amount','Next rate','At target'],[[j,x,fmt(rates[j]*100)+'%' if j<len(rates) else '',shifted[j]] for j,x in enumerate(flows)])
    return r

def _specific_tools():
    import zlib,json,base64
    tools=[]
    def add(title,cue,fields,fn,kw):
        tools.append(_specific('Extra calculators',title,cue,fields,fn,kw))
    add('Loan restructuring','the terms of a loan change after some payments. Use rates per payment, such as 0.5 for half a percent per month.',
        [fld('principal','Original amount borrowed',500000),percent('old','Old rate per payment',6),fld('term','Original number of payments',10),
         fld('paid','Payments already made',4),percent('new','New rate per payment',5),fld('remaining','Number of new payments',6)],_refinance,'refinance loan balance new payment')
    add('Simple interest rate','you know the starting amount, final amount and time, and interest is earned only on the starting amount.',
        [fld('start','Starting amount',100000),fld('end','Final amount',116000),fld('term','Number of periods',2)],_simple_rate,'solve rate simple')
    add('Payments forever','you know how much is in a fund and want equal withdrawals forever without using up the fund.',
        [fld('fund','Amount today',100000),percent('i','Interest per period',8)],_forever,'perpetuity capitalized value')
    add('How many payments?','you know the loan amount and regular payment and need the number of payments. The first payment is one period from now.',
        [fld('amount','Loan amount today',100000),fld('payment','Regular payment',15000),percent('i','Interest per payment',8)],_payment_count,'annuity solve N payoff')
    add('Diagram • changing rates','you want the total at any date on a diagram and also want today’s value at a single rate and the break-even rates.',
        [lst('amounts','Amounts, starting with today','-2000 0 2500 3500 0 0 0 -2000 4500','Enter 0 for an empty year and use a minus sign for money you pay.'),
         fld('rates','Rates between amounts (%)','4 4 4 5 5 6 6 6','plist','One rate per gap, or one rate for the entire diagram.'),
         fld('time','Target period, with 0 meaning today',5),percent('fixed','Single comparison rate for today’s value',8)],_flow_sheet,'cash flow diagram npv irr varying rates')
    layouts=json.loads(zlib.decompress(base64.b64decode(_WB_LAYOUTS)))
    for spec,line in zip(layouts,_WB_CUES):
        tools.append(_wb_make(spec,*line.split('|',1)))
    return tools

_WB_CUES="""Two contracts|one offer changes amount once and the other increases by the same number of dollars each year.
Rental house|you buy a house, collect monthly rent and sell it later. This shows whether the rent covers the cost of owning it.
Three projects|three projects last equally long and you want the one worth the most in today’s dollars.
Rising upkeep|two machines save money each year but maintenance rises by a percentage. Compare the yearly benefit after expenses.
Snowblowers|two machines wear out at different times and can be bought again. Compare the cost of keeping each option in service.
Savings payback|several kinds of savings pay for a machine and you need the number of months or years to recover its price.
Window savings|you know the yearly savings and want the interest rate where those savings just cover the purchase price.
Bond yield|a bond pays interest twice a year and you know its purchase price. Find the return per payment and per year.
Six projects|you have a triangle of return rates for six projects, but must work out the first two projects from costs and receipts.
Missing revenue|you know what a project is worth today after costs and need to recover its equal annual receipts and return.
Final payment|the diagram has five amounts, starting with a cost and ending with another cost after three years of receipts.
Advance and two returns|you get an advance today, spend money next year and get paid again in year two. Check both possible returns.
Asset values|you need a balance sheet after buildings and equipment have lost value over time.
Liquidity and profit|you have totals for assets, debts, inventory and sales and need several financial ratios at once.
Ratio strategies|you need to predict which of three actions improves a ratio. Enter 1 for an action you take and 0 for one you skip.
Income changes|two income statements are side by side and you need to see how each amount changed from the earlier year.
Biweekly loan|you pay every two weeks and the question gives a daily compounded rate or an annual effective rate.
Common lifespan|you have three equipment lifetimes and need the first year all three would wear out together after replacements.
Resale break-even|you need the selling price that makes two machines cost the same over a fixed number of years.
Four projects|four projects cost the same up front but have different annual benefits and lifetimes.
Missing cash|you are given ratios and must work backwards to find missing cash, inventory or other balance sheet amounts.
Current and equity ratios|the question gives short-term and long-term assets and debts and asks how easily the company can pay its bills.
Two possible returns|six amounts change direction more than once and the question asks for both interest rates that make the project break even.
Unequal machine lives|you need to compare two systems over repeated lifetimes or find the resale price at the end of a shorter study.
Rank three projects|you have to put three projects in order by today’s value and by how quickly they pay for themselves.
Runway repairs|two surfaces need periodic work forever and you must compare the cost of all future repairs in today’s dollars.
Lost project data|you have a project’s net value today, first cost and lifetime but the equal annual receipts and return are missing.
Three-year ERR|the project pays you today, costs money in year one, has nothing in year two and pays again in year three.
Six-project table|the first two projects have costs and annual benefits and the remaining four have a triangle of comparison rates.
Four lathes|four machines have the same lifetime and different prices and savings. Decide whether paying extra is worthwhile.
Car affordability|you know a car’s price and equivalent yearly cost and need the implied rate or how much you can afford.
Two savings plans|one plan starts with money today plus deposits each year and the other has only yearly deposits.
Upgrade savings|you compare two upgrades whose yearly savings change by a fixed dollar amount.
Flat or rising savings|one machine saves the same amount every year and another saves more each year.
Fuel efficiency|a heater changes the fuel needed to deliver the same power and you need the annual savings with flat or rising fuel prices.
Phone plans|you are comparing paying up front, making instalments or using a carrier plan with taxes and monthly charges.
Bleacher costs|you compare the yearly cost of two structures and one needs regular painting.
Build or buy|you can build equipment or buy it and both choices have labour, power, tax and maintenance costs.
Rent or buy|you want the resale price that would make buying as cheap as paying rent and a deposit.
New or used|a new and a used appliance have different lives, electricity bills, maintenance and resale values.
Early sale|the study ends before equipment wears out and the question gives what it can sell for at that earlier date.
Scooter costs|you compare scooters with different lives, energy bills and resale prices over repeated purchases.
Mailroom equipment|you compare two office machines by annual cost and by total cost over repeated lifetimes.
Five projects|five projects cost the same up front and you have each project’s annual benefit and lifetime.
Both system costs|you need both yearly and total costs for two systems plus the resale price that would make them tie in a shorter study.
Rising payback|you compare how long flat savings and savings that rise by a fixed dollar amount take to repay the cost.
Discounted payback|you have the same savings every year and want the payback time both with and without interest.
Five uneven savings|each of five years saves a different amount and you want the first year the savings cover the price.
Wall or curtains|two options reduce an expense and you want to know which repays its price sooner.
Shredder comparison|you need both the quickest payback and the better yearly benefit after counting the purchase cost.
Payback cutoff|you may buy either machine or both, but each has to recover its price within a given number of years.
Owners and lenders|you have a bank loan, shares and three possible dividends and need the average cost of raising money.
One-year return|you pay once today and receive one amount a year later. Find the return that makes the two amounts equivalent.
Value versus rate|you want a table of what a project is worth at different interest rates and where it crosses zero.
Equal receipts|you have equal yearly receipts and two trial interest rates and need an estimate between them.
Uneven receipts|you have four different receipts after the initial cost and want to estimate the return between two rates.
Buy or rent clothing|buying avoids a repeated rental bill and you want the interest rate where buying breaks even.
Growing savings and extras|savings increase each year and there are extra amounts at particular times. Find the return and yearly benefit.
Advertising forever|a campaign has expenses for a few years and brings in revenue that continues forever.
Small or large project|a higher percentage return competes with a larger dollar gain and you must decide if paying more is worth it.
Optional add-on|you can buy a machine alone or with extra equipment that increases the yearly savings.
One or several projects|a table gives returns for four projects and the question changes between choosing only one and accepting several.
Two diagrams|two choices each show an amount today and five yearly amounts. Compare the extra return from changing from A to B.
Three diagrams|three alternatives show money paid or received from today through year six and you have to choose one.
Quarterly bond yield|you know the bond price and coupon payments and need the return per quarter and per year.
Missing project B|the return for B is missing in a six-project table but you know B’s cost and yearly benefit.
Receipt count and life|the stated lifetime differs from the number of annual payments and you need to see what each assumption gives.
Project balances|three amounts can produce two returns and you have to track how much remains after each year.
Delivery contract|payments change direction several times and the question gives two starting estimates to look for different returns.
Sign changes|you must count switches between money received and money paid to bound the number of possible returns. Zeros are skipped.
Two-year advance|a payment today is followed by an expense and a final receipt. Compare both rates with the project’s outside earning rate.
Misleading return|a positive return may give the wrong decision because money changes direction several times.
Construction contract|a contract has both payments and receipts and you must compare the exact and approximate external rates of return.
Machine return|a machine saves the same amount each year and can be sold at the end. Check the return against the required minimum.
Software advance|you receive money up front and again after paying a development expense. Compare the two external return calculations.
Startup funding|friends and family contribute money and a bank lends the rest. Find cash and owner value after purchases.
Private investors|several investors contribute to a startup and you need each investor’s share after the business borrows and buys assets.
Balance sheet totals|you have individual asset and debt amounts and want total assets, liabilities and the owners’ share.
Bookkeeping entries|the question gives starting balances and a series of business transactions. Find the closing balances and profit.
Net income|you have sales, fees, operating costs, interest and taxes and want the profit remaining.
Earnings statement|you need to reconstruct profit or a missing interest expense from an abbreviated earnings statement.
Accounts payable|you need to find unpaid supplier bills after accounting for how much value equipment has lost.
Change and share|you have two years of accounts and need both the change over time and each item’s share of the total.
Debt and equity|two balance sheets ask what fraction of the company is funded by debt or by its owners.
Scrambled accounts|you need to organize two years of mixed accounts and check whether the reported totals balance.
Earnings per share|the question asks about shares, dividends, stock price or investor returns along with liquidity ratios.
Industry benchmarks|you have company accounts and industry averages and need to compare each ratio over several years.
Missing current totals|you know total assets, long-term assets, net worth and long-term debt and need the current ratio.
Purchase survey|a survey separates definite and probable buyers and gives one percentage for people who know about and can get the product.
Launch forecast|a survey includes several levels of buying interest and you also have awareness and store availability.
Bass adoption|you are given innovation and imitation rates and need to see when the most new people will start buying.
ATAR profit|you have awareness, trial, availability and repeat purchase rates and need units sold and annual profit.
Yearly repair list|you have a separate repair bill for each year and want the cheapest age to sell a machine.
Keep or replace|you can keep old equipment or buy a replacement. Compare the cheapest remaining life of each.
Three equipment lives|three items each have installation costs and yearly upkeep that rises by a fixed amount. Find the cheapest age to replace each.
First-week outages|you know how many failures happened in total and how many occurred within a week of maintenance.
Bearing replacement|a bearing’s lifetime follows a normal distribution and you want the cheapest gap between scheduled replacements.
Fixed maintenance interval|you know average life, its standard deviation and the costs of scheduled and unexpected repairs. Compare a list of intervals.
Press maintenance|you are choosing how many operating hours to wait between planned repairs to minimize cost per hour.
Two withdrawals|the question gives an annual rate compounded several times per year and two withdrawals at different dates.
Book value|equipment loses the same percentage of its remaining value each year and you need its value after a given time.
Changing rates diagram|you have arrows from period 0 through 8 and rates change along the way. A downward arrow is negative and an empty period is zero.
Matching depreciation|you need the percentage loss that gives the same value as losing a fixed dollar amount every year.
Bond price|you know the face value, coupon and market rates and want what a buyer should pay today.
Last loan payment|you pay more than the scheduled amount and want the earlier payoff date and the smaller final payment.
Two payment series|you have two groups of equal payments starting in different years and want their value today and later.
Maintenance forever|a repair repeats every few years forever and you need the amount to collect each year to pay for it.
First revenue|receipts start late and change by a fixed dollar amount each year. You need the first receipt.
Increasing deposits|you deposit more by the same dollar amount each time, then withdraw equal amounts from the fund.
Retirement deposits|each deposit grows by a fixed percentage and withdrawals after retirement are equal.
Annual recovery|you buy equipment and sell it at the end. Find how much you must recover each year to cover the purchase.
Equivalent loss rate|you compare a fixed yearly loss in value with losing a percentage of the remaining value.
Unknown loan rate|you know how much was borrowed, each equal payment and the number of payments and want the interest rate.
Value on two dates|you have two delayed groups of equal payments and want their combined value at two specified years.
Two deposits|you deposit two amounts at different times and interest is added every month.
Annual to monthly|you know how much an investment grew and need both its yearly and monthly rates.
Minimum annual savings|you need the least yearly savings that justify a purchase after allowing for resale.
Quarterly bond price|a bond pays interest every three months and you need its value today.
Faster loan payoff|the borrower raises each payment and you need the new number of payments and the last amount due.
Quarterly payback|savings arrive every three months and you want how many quarters it takes to recover the cost with interest.
Growing withdrawals|deposits rise by a fixed amount each quarter and later yearly withdrawals grow by a percentage.
Three quarters per year|you save in only three quarters each year and later withdraw every quarter in retirement.
Maintenance and increases|repairs continue forever but the amounts collected to cover them rise by a fixed dollar amount for a limited time.
Mixed payment timing|three sources pay at different intervals and the account earns interest every quarter. Find their combined value today.""".splitlines()
_WB_LAYOUTS=b"""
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
UuPLHnYdS40vCy3YhBb41onBGYPdStWrCXDGYJfnWGocyBY8y1LjjVlqvA1LjVey1HiEpcanLDVexFLj1Sw13pilxtuw1HglS41HWGp8ylLj
RSw1Xs1S441ZarwNS41XstR4hKXGpyw1XsRS49UstRJk4sBS4+1Yapz0sOtYapwUWrAJLfCtE4MzCrt1qlcT4IzCbo6lxoFswbMsNd6Ypcbb
sNR4JUuNR1hqfMpS40UsNV7NUuONWWq8DUuNV7LUeISlxqcsNV7EUuPVLDXemKXG27DUeCVLjUdYanzKUuNFLDVezVIrQiZgqfF2LDVOe9h1
LDVOCy3YhBb41onBGYXdOtWrCXBGYTfHUuNAtuBZlhpvzFLjbVhqvJKlxiMsNT5lqfEilhqvZqnxxiw13oalxitZajzCUuNTlhovYqnxapYa
b8xS421YarySpcYjLDU+ZanxIpYar2apFSETsNR4O5YaZz3sOpYaZ4UWbEILfOvE4IzCbp3q1QQ4o7CbY6lxIFvwLEuNN2ap8TYsNV7JUuMR
lhqfstR4EUuNV7PUeGOWGm/DUuOVLDUeYanxKUuNF7HUeDVLjTdmqfE2LDVeyVLjEZYan7LUeBFLjVez1IqQCVhqvB1LjfMedh1LjfNCCzah
Bb51YnBGYbdO9WoCnFHYzbHUOJAteJalxhuz1HgblhqvZKnxCEuNT1lqvIilxqtZarwxS423YanxSpYaj7DU+JSlxotYaryapcYbs9R4G5Ya
r2Sp8QhLjU9ZaryIpcarWWpFyAQsNd6Opca7HnYdS413hRZsQgt868TgjMJunerVBDijsJtjqXEgW/AsS403ZqnxNiw1XslS4xGWGp+y1HgR
S41Xs9R4Y5Yab8NS45UsNR5hqfEpS40XsdR4NUuNN2ap8TYsNV7JUuMRlhqfstR4EUuNV7PUipAJWGq8CUvtvzvLO1NVr9/9sjue9s/7p58X
//kf/3PxaXf8tDu9bB8Xx90vu6eX3WL79G5x2n38dDhuj78t3u0eHvdPu962fzKP1Zkx6XeP26enXsHVNV2a/67f9/fd9aF2eHzcHhfbj4eX
p9MfrIFGxODp66cnc4/d3z7tnp57bbxAzvhg7QQWv+22x+era4Eif/lweNwtXp72p+dBwBAuvnPPsz/99pWRKbuTTSTeH59PvYGn4xaea0ZI
WfP64osH6/+r61ddIPXD/uen3bvF/unhuPu4ezp5Oe3l4KG63EMJ86bxT4dfXe2a1kPo9en4skOLT7v+n+P2tPMSZpH8zf7nD4EIA5Efdg8H
W71TGbPC883r778f3QAq7cPL8V1vlyv/1gTCPQbC7vhx+9Q/3OK7v1zBU9h/jdp7qPoffSwlCtmWdHhOKjHV+u0u/NmYh79K8M/zw/ax93dC
h0Kf5IuZuvn66dTH0OGxf9x3i6+NS6w3gnvaOvl+937/lCxh34HsHvp2dngaWW381zf5/hbbk/3NGr9H88yHb/bvPh32Tyf47bh73r97MRXp
fwn/ZsWC7wAQi+fT9vTyfGXrqx91Ce76V8F/55DKfVjhhzUU2cD1Hq5v7NU8llHSgZIOlXSopEMlQEEVgGD2+sZeUYkAJQKVCFQiUAkQqgSw
xuz1jb2iEglKJCqRqESiEqAHCOBA2Osbe0UlCpQoVKJQiUIlkOwqIKPXXt/YKyrRoESjEo1KNCqB1C0B+Wn2+sZeQYlcOiVyCUrchxV+WEOR
DVzv4frGXlEJASUElRBUQlAJvFaT8O7QXt/YKyqhoISiEopKKCqBRWIJK+H2+sZeUQkDJQyVMFTCUAkseUhY17HXN/aKSiBiJUasxIiVGLES
IlZCxEqIWOkjVkLESoxYiRErMWIlRKyEiJUQsdJHrISIlRixEiNWYsRKiFgJESshYqWPWAkRKzFiJUasxIiVELESIlZCxEofsRIiVmLESoxY
iRErIWIlRKyEiJU+YiVErMSIlRixEiNWQsRKiFgJESt9xCqIWIURqzBiFUasgohVELEKIlb5iFUQsQojVmHEKoxYBRGrIGIVRKzyEasgYhVG
rMKIVRixCiJWQcQqiFjlI1ZBxCqMWIURqzBiFUSsgohVELHKR6yCiFUYsQojVmHEKohYBRGrIGKVj1gFEaswYhVGrMKIVRCxCiJWQcQqH7EK
IlZhxCqMWIURqyBiFUSsgohVPmIVRKzCiFUYsQojVkHEKohYBRGrfMQqiFiFEaswYhVGrIKIVRCxCiJW+YhVELEKI1ZhxCqMWAURqyBiFUSs
8hGrIWI1RqzGiNUYsRoiVkPEaohY7SNWQ8RqjFiNEasxYjVErIaI1RCx2keshojVGLEaI1ZjxGqIWA0RqyFitX0l+vb632EwfgMjcBiSna1L
+HGxG+TF10r6YdoNH9RMl4V+H8zUzHBrmCoJeDFoxk2jqVIgoM4mgSL+ptkpeTV8mZkEpm4ePLiOTQIFvmnutJ8ECnBr1Dv9fE1cw0j1zDM4
KRoeg0eN7CKTyci9xKgmUpsV+AG4q663aF1CqYQwuYYB81gp2C2Wvq5/H07yg8lt55Au/qDLzINOA3F5NQoRGVWkI4oyQbVsE1TLyqBaRoLK
Juumalpd3bj5IsxP4pVCPq9SyAWVQnKVQuoqhbSpFFJZKSRSKSRXKfrqpruGmWBskeYf8Slw5unqbrJG8/rdv7yYmTmsxwxA4doYusK7AJ/P
BZFT/RZ+ntwoZXkvemNn7jA/bWe865YS0NJbfmOXF2DSG73tH68QzcZ3+u54eNiNFrK+3/3L7uF0lXpGis/o5rM3BGa0o9sOfo5oiBQlV9FF
fpF7tyo4zqFzi/wi2pFe3I6D+822Y1c20Y5DRRe0YxD73HacuXu2HcMjjdoxPmbiTUAjx68ucPwq5/hVneNXbRy/qnT8KuL4Vcbx980cf3eB
4+9yjr+rc/xdG8ffVTr+LuL4u4zj30QcH3mnECzrtXqVK8yrXFgRLDRgExrgQWHlVxkjoF2nejWB6SjI597kig7XOLMg3zUD+e4CkO9yIN/V
gXzXBuS7SpDvIiDfZUC+awby3QUg3+VAvqsD+a4NyHeVIN9FQL7LgHzXDOS7C0C+y4F8VwfyXRuQ7ypBvouAfJcB+RIgHF67NAN5cXXD4I1N
oQGb0AAPCiv/FigC8nWqVxOYjoJ8bndTgeGV3d30TEU9yIsLQF7kQF7UgbxoA/KiEuRFBORFBuRFM5AXF4C8yIG8qAN50QbkRSXIiwjIiwzI
i2YgLy4AeZEDeVEH8qINyItKkBcRkBcZkC8BwuG1eDOQl1c3HN6oFxqwCQ3woLDyb+kjIF+nejWB6SjI5/ZSFRJzBLIgL5uBvLwA5GUO5GUd
yMs2IC8rQV5GQF5mQF42A3l5AcjLHMjLOpCXbUBeVoK8jIC8zIC8bAby8gKQlzmQl3UgL9uAvKwEeRkBeZkB+RIgHNKWmoG8sq83bt2nIgM2
oQEeFFY+iyoC8nWqVxOYjoJ8budWoTCHKwvyqhnIqwtAXuVAXtWBvGoD8qoS5FUE5FUG5FUzkFcXgLzKgbyqA3nVBuRVJcirCMirDMirZiCv
LgB5lQN5VQfyqg3Iq0qQVxGQVxmQLwHCIa20Gchrm65y6z4VGbAJDfCgsPJZrhGQr1O9msB0FORz+8QKjTm2WZDXzUBeXwDyOgfyug7kdRuQ
15UgryMgrzMgr5uBvL4A5HUO5HUdyOs2IK8rQV5HQF5nQF43A3l9AcjrHMjrOpDXbUBeV4K8joC8zoB8CRAOaf+tQF4ur24kMAYKDdiEBnhQ
WHkWwjnIV6peTWA6BvIytyutXCIHIgfyZyqqQV4uy0FeLjMgL5dVIC+XTUBeLutAXi7PQV4u0yDfyPGrCxy/yjl+Vef4VRvHryodv4o4fpVx
/H0zx99d4Pi7nOPv6hx/18bxd5WOv4s4/i7j+DdlQBjQspqBPLm6UcDoKjRgExrgQWHlWWIRkK9TvZrAdBTkc3vgSoIctSzIk2YgTy4AeZID
eVIH8qQNyJNKkCcRkCcZkCfNQJ5cAPIkB/KkDuRJG5AnlSBPIiBPMiBPmoH8Bcn/Mpf8L+uS/2Wb5H9ZmfwvI8n/Sce/KQTCgTbbDOTp1Y0G
xm2hAZvQAA8KK8/ijYB8nerVBKajIJ/bcVdS5BBnQZ42A3l6AcjTHMjTOpCnbUCeVoI8jYA8zYA8bQby9AKQpzmQp3UgT9uAPK0EeRoBeZoB
edoM5OkFIE9zIE/rQL4Nl1NWcjllhMuZdPybQiActjVoBvLs6oZAG2WFFmxCCzwqrPw2CxGUr1O9muB0FOVzG/xKhps8ZFGeNUN5dgHKsxzK
szqUZ21QnlWiPIugPMugPGuG8uwClGc5lGd1KM/aoDyrRHkWQXmWQXnWDOXZBSjPcijP6lCetUF5VonyLILyLIPyJUA47DvTDOUNJZXAnjWF
FmxCCzwqrPw+OBGUr1O9muB0FOVznFfJcReeLMo347zKCzivMsd5lXWcV9mG8yorOa8ywnmVGc6rbMZ5lRdwXmWO8yrrOK+yDedVVnJeZYTz
KjOcV9mM8yov4LzKHOdV1nFeZRvOq6zkvMoI51VmOK9FQDhsDNYM5bse5SlsKlZowSa0wKPCym9UFkH5OtWrCU5HUT5HepUdbpOWRflmpFd5
AelV5kivso70KtuQXmUl6VVGSK8yQ3qVzUiv8gLSq8yRXmUd6VW2Ib3KStKrjJBeZYb0KpuRXuUFpFeZI73KOtKrbEN6lZWkVxkhvcoM6bUI
CIedG5uhvOhRnsGuj4UWbEILPCqs/E6SEZSvU72a4HQU5XOsV4nxlWW9ymasV3kB61XmWK+yjvUq27BeZSXrVUZYrzLDepXNWK/yAtarzLFe
ZR3rVbZhvcpK1quMsF5lhvUqm7Fe5QWsV5ljvco61qtsw3qVlaxXGWG9ygzrtQgIh611m6G87FGew7a8hRZsQgs8Kqz8Vr8RlK9TvZrgdBTl
c7RXKXGj4SzKN6O9ygtorzJHe5V1tFfZhvYqK2mvMkJ7lRnaq2xGe5UX0F5ljvYq62ivsg3tVVbSXmWE9ioztFfZjPYqL6C9yhztVdbRXmUb
2quspL3KCO1VZmivRUA47H3eDOVVj/Id7JteaMEmtMCjwsrvxR5B+TrVqwlOR1E+x3uVCneCz6J8M96rvID3KnO8V1nHe5VteK+ykvcqI7xX
meG9yma8V3kB71XmeK+yjvcq2/BeZSXvVUZ4rzLDe5XNeK/yAt6rzPFeZR3vVbbhvcpK3quM8F5lhvdaBITD4RTNUF73KC/gYItCCzahBR4V
Vv6wjAjK16leTXA6ivI54qvUeFRHFuWbEV/lBcRXmSO+yjriq2xDfJWVxFcZIb7KDPFVNiO+yguIrzJHfJV1xFfZhvgqK4mvMkJ8lRniq2xG
fJUXEF9ljvgq64ivsg3xVVYSX2WE+CozxNciIBxOD2qF8mrZo7yEk4cKLdiEFnhUWPnTjM5RvlL1aoLTMZRXOearWuJZSjmUV82Yr+oC5qvK
MV9VHfNVtWG+qkrmq4owX1WG+aqaMV/VBcxXlWO+qjrmq2rDfFWVzFcVYb6qDPNVNWO+qguYryrHfFV1zFfVhvmqKpmvKsJ8VRnmawkQBse7
NUN50qO8gqPhCi3YhBZ4VFj54+YiKF+nejXB6SjK56iviuBhd1mUb0Z9VRdQX1WO+qrqqK+qDfVVVVJfVYT6qjLUV9WM+qouoL6qHPVV1VFf
VRvqq6qkvqoI9VVlqK+qGfVVXUB9VTnqq6qjvqo21FdVSX1VEeqrylBfi4BwOH+zGcrTHuU1nN1ZaMEmtMCjwsqfBxpB+TrVqwlOR1E+x31V
FE8jzaJ8M+6ruoD7qnLcV1XHfVVtuK+qkvuqItxXleG+qmbcV3UB91XluK+qjvuq2nBfVSX3VUW4ryrDfVXNuK/qAu6rynFfVR33VbXhvqpK
7quKcF9VhvtaBITDAcnNUN4eUguHKxdasAkt8Kiw8gc2R1C+TvVqgtNRlM9xXxXD46KzKN+M+6ou4L6qHPdV1XFfVRvuq6rkvqoI91VluK+q
GfdVXcB9VTnuq6rjvqo23FdVyX1VEe6rynBfVTPuq7qA+6py3FdVx31VbbivqpL7qiLcV5XhvhYB4XCCfTOU5z3KO+6r4oUWbEILPCpgsEVR
vk71aoLTUZTPcV8VcKpUlvuqmnFf1QXcV5Xjvqo67qtqw31VldxXFeG+qgz3VTXjvqoLuK8qx31VddxX1Yb7qiq5ryrCfVUZ7qtqxn1VF3Bf
VY77quq4r6oN91VVcl9VhPuqMtzXIiAE7qtqx31V5rxXx31VXaEFm9ACjwoYbFGUr1O9muB0FOVz3FcFnCqV5b6qZtxXdQH3VeW4r6qO+6ra
cF9VJfdVRbivKsN9Vc24r+oC7qvKcV9VHfdVteG+qkruq4pwX1WG+6qacV/VBdxXleO+qjruq2rDfVWV3FcV4b6qDPe1CAiB+6racV+V6FHe
cV+VKLRgE1rgUQGDLYrydapXE5yOonyO+6owvrLcV9WM+6ou4L6qHPdV1XFfVRvuq6rkvqoI91VluK+qGfdVXcB9VTnuq6rjvqo23FdVyX1V
Ee6rynBfVTPuq7qA+6py3FdVx31VbbivqpL7qiLcV5XhvhYBIXBfVTvuq5I9yjvuq5KFFmxCCzwqYLBFUb5O9WqC01GUz3FfFXCqVJb7qppx
X9UF3FeV476qOu6rasN9VZXcVxXhvqoM91U1476qC7ivKsd9VXXcV9WG+6oqua8qwn1VGe6rasZ9VRdwX1WO+6rquK+qDfdVVXJfVYT7qjLc
1yIgBO6rasd9VapHecd9VarQgk1ogUcFDLYoytepXk1wOoryOe6rAk6VynJfVTPuq7qA+6py3FdVx31VbbivqpL7qiLcV5Xhvqpm3Fd1AfdV
5bivqo77qtpwX1Ul91VFuK8qw31Vzbiv6gLuq8pxX1Ud91W14b6qSu6rinBfVYb7WgSEwH1V7bivSvco77ivShdasAkt8KiAwRZF+TrVqwlO
R1E+x31VwKlSWe6rasZ9VRdwX1WO+6rquK+qDfdVVXJfVYT7qjLcV9WM+6ou4L6qHPdV1XFfVRvuq6rkvqoI91VluK+qGfdVXcB9VTnuq6rj
vqo23FdVyX1VEe6rynBfi4AQuK+qHfdVL3uUd9xXvSy0YBNa4FEBgy2G8pWqVxOcjqG8znFfNXCqdJb7qptxX/UF3Fed477qOu6rbsN91ZXc
Vx3hvuoM91U3477qC7ivOsd91XXcV92G+6orua86wn3VGe6rbsZ91RdwX3WO+6rruK+6DfdVV3JfdYT7qjPc1xIg1MB91e24r5r0KO+4r5oU
WrAJLfCogMEWRfk61asJTkdRPsd91cCp0lnuq27GfdUXcF91jvuq67ivug33VVdyX3WE+6oz3FfdjPuqL+C+6hz3VddxX3Ub7quu5L7qCPdV
Z7ivuhn3VV/AfdU57quu477qNtxXXcl91RHuq85wX4uAELivuh33VdMe5R33VdNCCzahBR4VMNiiKF+nejXB6SjK57ivGjhVOst91c24r/oC
7qvOcV91HfdVt+G+6kruq45wX3WG+6qbcV/1BdxXneO+6jruq27DfdWV3Fcd4b7qDPdVN+O+6gu4rzrHfdV13FfdhvuqK7mvOsJ91RnuaxEQ
AvdVN+G+/nfzl+++EWa0/Oen3avfdtvj4tPx8C+7h9Pz4j//438u/o4sF7/sjs8vz/3H6+WyL/lP/9Q/CDGfrr55/f33xsWEXp+OL7u+03h6
etk+Lj68HN897hbH7WlnrTHlDVb/af9+1/vn+n1vTl/6/+lv97w4vF88746/7B+GsuYhf/i4fXxcPByee3vJEkVWh8fH3sbtx8PL0+kPXoB5
ga214OqazomYLPw/bY+9e/AeyzmRzovgXQhNC701nroHTznjvjbusp4y/xi19+gZqzb+++CN7/5yBXcLf2dePv67edLX797tT/vD0xZd6orZ
f7FcNy73vP1l//Tzc7SoabRfPz0cdx93T6dt6sHsa/MPB1OzoVn9z2+v/x2C6MZGD/hpHP7fv/5xbduXcxHU84A9xjNvo2MKI3BDrsG7s1q7
sVae1ErdCcmuUsZqXw0AA2YCfLj6h9uNwMs/Q/xmQEl3NZy5WXfBzXjqZuZUUNMAIGDObuebTNZke+ocaukSWjrvpGj/Y4IrW2P34xq7T9aY
C8EYpP7jH6+ufdN0Xnt7/qMY/eiU23YWfLft0t19Ik0KpFeHxdPh9KFvZldv0+hsNH1zeHo+7Y6Lb3ZbQObnx75d9XDz9G6xfTkdPm5P+4fF
42H7bndEjCbdZRhNhMdoNYfRxDTuH5wNDlG6ZYCgry0KLvZPi93L8fDsMZSoQcyDKCkRNOv2f9mfPsAzwk2FKpCly4msvzPPSiOCWz+C0VGk
s44LbxAvFbgsitTWOaGaeCldhuf2qcvwnJISPKd0Ds97Rw14TrpkOybQtIgaIS+RKeTtBW7UNbh6Tqt58FCrTmrt0cFFLVRPGmWdpYiypBvu
eI6yJJGBZpTcEA+zRGXu556h8H46dT99deMaCMRNFJCJvsqbTc12thzV0GVcDV16T8WxmJJ8zd2Pa+4+WXMuFHO47v3VRXCdktGPTnnQ6kJ0
t401Bu8+gueVlIG83fbl8DIZfu+f3u0+7fp/emCCYfjubw+PL8/7X3aI8sw4fo1/XXi87wDv10+m49g+L7aLT7vjwy4Y0TLX7od7eGFRIGzh
oAefBXGj57nxM2Mo0EsS2c0LcBRgZkBfcIcOBXpJ2s0I3BLCjUlk8b//1+LPvXv9EL13gAYH+JLGFhor2YUl78KSvzwv3DrjmTJjJ4spU1Nl
viQqIzIsspoUsTNeyqb3M9HKY/cT0/v5kv5+dHq/sAg9N2k9KWK3JiGDSdir2rgNg49EOruzCKWxQnRSiMUKsUkhHitk6u77fki0OO368da7
xfvD0dhlbQ97TBtpf9k/PfWt4/TheHj5+UPcfhFRSGMK5bnC6LOqiEIWU6jPFcb8wpcRhTyikNs12L0dckQHAQaOPvTBtXv62YxBr0axduXi
6crFzJWLiyv3/2Z/7JusHcfY4HgNDdM20N/5Yv7/N/Z3Y9ZraG62gf7OQbL7MC3PffkOyndY3n5Y4YeRVOelBEgJlBIoZT+s8cMgC2yqfweM
vrFQAYGf7LwQkxw4D73F64eH3adT8Ifvd6aXSI1setkb27qhDWXvxxvcj7r5I4wRGM3fsWtwR2b22O/8HVn+jqLBHc3uQcEzjmfJWHNRSbMj
xTDQZF128MKwPsKZY2j3t4enXWpgxOI8PVTdXYUa3177/urWN5GIzvwkmomIvXbp090xoVRlDZVXoaq319jRZcoND+RbeNJLOv9EKvJE7Mp7
I66UL7NPpK9CVW+vsZ/MlBuePF9ueHKPUleJ1X2D4rlH58vIo/Mr77boi0IT+DdhpEJjuLHjKIDrUWOB4WNUFx90UdTFET7v8MtSI66fKWYJ
xd2gmKFiN2FVGDc3djADwXZjR1LQD5zdhSfuIoa7cLyLQDS+818oVizccu2/MOw+zm7ZXaVmD3Y7sX7071bwt4/9oP1pe+r/4KYRL0+7X3ZP
i9d2teh28f7x8OszTh/MKxu/SLRU+UWi/mHMuw67KrRYmgHe66vrV+ORNg4lJwVv+4JseVaw12hfP9iCBDRG9U2K9fq6LqaNYDGK2rqYtnGx
XpuIaqNYjIE2GbVtXKzXpqJPyrAYB20qqm1crNemo7ZxLNaBNh3VNi52ayZrY3U4Ireh8Dq++NNZUE38ZmFn8XH/1M9PU/KR8e1tZARpDDVW
GI1uLHW7+M//9/8zTwdjqx/3H+1cGkaKNswwLjHs3IgMP16BM15DEGHMYVC50vgxLE2gNCwZ2CuUJuelKZSmUJoOpel5aRjhChjuCTaUZuel
oZMWMDiwVyjNg9J+xNk5lHSLZt3ZTlzf28v2eNz+Zl7IeQfeBi4iwePcBgYnV9u7bu42d0M9+RoggbfuAn+kbyPmboN1j7WK9YU1gT5eZ2+T
H/Z0UBMdj6wxwVtt/BHe0IZjz9iiUtfNSMHIL94J9098s8SavEFQBpffIPaCb6JLeEFTit9CLO1rNRckN8MN7LcO1YvECmHQ9hLqTVYpxh4q
dCFyIwb1JKF+aKwJ9f2shGFI38jB+v6b8s4RNKF+aN0J9f0Yh2NLQYUuoG/0YD1LqB/gIKG+b8MdNsAbPai3r+4G/YmXdwGAJNcgTZE/Hz99
2L18XHx3PLx7eTCvDuB10+nl3f6weNz//OFk4BdGD5KGr5hmBw+KjsYEfzLaFrcG8V+JSNc1Kf7D4/5df+/FD58Op3788mr0+gaXpyYy3+/e
P/aTul0/7tltP5rBSqxjVmw0tgjsojGzxqUnZrEuYtRYYmrUuT18NDqZs2dcusSescTUHsoiLupGQ5w5k8alS0waS0xN4iJikhiNk+ZMGpcu
MWksMTVJ6IhJcjTYmjNpXLrEpLHE1CRNIyYpFBElJo1Ll5g0lpia1HcnsbGmBQ5vS3zMKJl7BzNYkCjH58efspsbf0I5u2A7eoaEQpvdMnNT
FZRJDJ7tYYzT9de7yPqrPc/rBwfDyQVYGD4HlXw1qcKraQUFA+y7yafb8+G2gm4QTiQgcOiBu67huoHrPVxxFKugk4ONrgnspe2ua7hu4HoP
Vy8MPRjsn0pgi1Z3XcN1A9d7uHphWBOCbfkI7Pznrmu4buB6D1cvDMsqsNsTgQ2l3HUN1w1c7+HqhSUISxCWICxBWIKwBGEZCisQhhUpoL+7
6xquG7jewzWYBfStzCwpXEOLm58E+OplgbNvA/+J4GmcYYnhs2QFkwEfRSyo07ugmkTgtLvs7XjBpMAHKQtCZh1EgQjqZJ29XX4NV8JzSRqZ
HEg++rFwciDZjFR6cuBgbcY9q6Ats6BlrYLGIoLQXWXdI+dutwmgggUNdxO0RRG0jE32dmrudvcBIrEAH+6DJi+CBnifvZ3OrfTKYJnudeCQ
XLnb4EmwvhI3V8t85OlImEwg/+2syT5hzfcjb2fND5Imgv7mPD7j0xtz8M8SIejGzQYAIW5goA8hegNDeGjQ0dlO0EtF2QVxwdWc4P2M4F1K
0PV9MHd2hw3h8/Vf7KgKGt7NEhEq/mBDD5p4MJawLyt4PyN4lxJ0/TLM2hUPH4yHD2Z+YVhpiSlq0MEnno0nTMwK3s8I3qUE3bABlgzsrvL+
2brw2fovdnYCPUn82YbxR+LZuoSJWcH7GcG7lKAb1cB6hd1L2T+bCJ+t/2KnOdA7xp9tGB4lnk0kTMwK3s8I3qUE3aALFkvsDqL+2WT4bP0X
O1+CHj/+bMPoLfFsMmFiVvB+RvAuJejGhDcCB1/Bs6nw2WymYYcPpxIPN4wuEw+nEjZmBe9nBO/igrgKZWkIj7u/2WWnf33ZHk+74+Nvi4fD
y6fD0+Knw9M7XHzSdoCwfdgtftk+vuwgCy2fIqate50uuzIVeev1fNqavjJMjdbG8O+2v5n82OevfrOzLI534nbO5k31MqYr/mZ7ejnuT78t
jEw//RIo9JcPh8fd4uVpf/KJytTmo3937Kd2i0/bff+cYu55qGOPHH51JB/7NByexqXVmFll+CjU8kne9B17III5bD/sHnr/hjI4X7e+Br/t
tg8fTDrg/vAulk1sXQy+MtX2FE1Pth41hj/tTkGi86iIRkuTZZzLvjZZip8Oj7baftvvHt+dzbOdo0YF16+/jxSzU4S/bR9O8IT7h+i8nVra
zbeHjzYhyiWUJ29tpxnv3/dDMJOhCYUnWocs6t7VLpnmGhwf4bBCmrAGINSw0afxajx7pS8xvA/SU+xBddA8dSqjuC9g+gxXfZHsZUhYpkjU
0HKU0KsdXvvUbC1AMV0uU3fUFu1cNOTuSBvd0fxwI8D7dJkYbaPTMJDvwWkjSt7rd//yYlog0O+AegzuGSoS8dg9g/v5Lap+Cz9PbvT2bcJ4
m/i15NcQ8hGPjWiK9+AIHzskSoR2xt1YpIBWEs3lxtYPgDE4PrhLorOnZywn51/0SiK0XfMqeUw695jYAZk29fr2bvH108Mf3LuP/d98WvZ1
D9l/fTr8+rS4XRx3PbY/QW9EyQWvQkxxOyAH9gZVUjCRR3riVjkBPX7aPe3eG+v5bJ9HbTo8cC+7LLHnllBqHz+SK7xUk0xnSu0YB9J8X58n
CxttbgU0knm8PNPmi6K2pe7GucfjMreRMuaWdvOw2C3p9I6+5HDH6Q3DIrfnRdaTIncRT/U2uRz9ggTsoKT3KZ/YNCribJokYI+LWJsICYts
JkVWsTR1apOvN0WVNxT1Zk+tDkvcnpu0nhS5O6+yzaTIajR4u4LedlRkPa0PGM+41oqPFV+ad010ujT/+nxp3jXNycuF1+cvF1xDnCq8jSkU
RW8rqKWUFbw8oEAtGym8iymMvY1YRRQCp26kcBVRaNk2U4XrmEJ6rnAdUxirlE1MIf/cfPXX7nLrLnfusnKXNazSm2V6h5kWOyPZ6rCWD2hp
ri6FHD5EiyooqrCoctnm8OFcQIOARgGNAtqlp8OHsRhzGRn9FcTchxV+WOOHDX4IhQkIExQmKExQmKCw/XCPH4Y3FKYd4hsK+znOEKPA6LIt
LRhVEJbI1ja/3ECvCk15kq1tKy0q2Q8nOA6/7bf0cquDCPcYo/X7+WRt91A3jhNASZdZUoanDpeU78J4SoyLiMib3kVMv716i3dMKJVZQ8V0
TRs67Uy54YF81CfWvilR+SeSkSe6u/LeSCjV2SdSV6Gqt9fY5WfKDU+eLzc8uW++qRc4lC7zj64jj7668m5LKCW5R3dsTK/q7TUOGzLlvItm
ynkXzZTzLhqgKrlzDc2zQikQP8c+Wl95/yaUsqyPgiz2NYowki03+DJfbvBlvtzgy3y5wZceua0vE8+dBz4aA77Nla+I6NqlwdybECUBh2/c
GA16yZsRGN3i3wbwhuFbDFKpxOx6143ejGDAgcuNG8AC5Ny4OQQAFX5zferNqCW5Bgrq7/CLISKswi9r/wUeyfG9gnBzYewpAfiFY4O4sSN6
aEU3dqAMTQ9u4Xrfm5HbXX0GzwbfMDJAz9p/oRiDfl3If+lwKux2cNkeH/c7OxP+uH9+Nu/2joZP0I+3Fu/NglY/ANvZF4Wwxunmw5aAGFD7
Jgze77b7d4vtaXHaf9wt/m13POBUwlJQ/k87xcZlP66YmpnjWnZi+V4XlFP7XvRht//kFyn9phd/ORz/2o8snw+PLyYD0svYfCS3OPxop9N+
Nv16oFz049LjRy/Cp8uzni+cWJ617KXx8iydW511vv7uv5np/NE9U2yfB+fa713dLd5vH06HY7QYciMef8OajgzErQf9oyWWZ63LhqdJleLT
tdnofMy6pv9l8QJBOKq9s9K4m8mrn7bPZjk//SRyXDK1MmvcHFAAKYvsbe8j30VyfOBnqGIupqFWxmpwTZNDh8Xp2cZjEZ1k2HuD8sj2tj5O
7nOWUdhow36Kb08BERLYyeN2vkVvJO7F7Es6FyXF9+rq7sUHAi7lfG5R1wW3s6x0UZfz6KKuNxhYdEb1sKg7ulFqURe4aNfQBlJzJK+KjOZI
LLWLBuUiHSWRKGRTj0d1yrR97ApvO2sfdkBmSvDjr4fF8XCALTFgIXbx0/Zx+/Sw892NI09snz9YetvitPjjYuk2gUCM/mH/81PfuvdP+5OB
IlPMdx+OsDGSJibDPCJvOrlXux6HxwrkmQKzy0VItErII4bbB1jtnx+OJuNyG31r5uw0EEjOAc+aYH6jkd/UkIDed7rvbd/j3n9GbqL9ysls
2ZCV1xd+dl1UsjQJNScLD4jbAXX6GjwUX+jHGoQtHP8B2iB3GzEaOdeQutQGQ0b6Bmob3BzdivEK7Rhjwrd9gO76Z7JRiq073ErSB3vnZqE/
/F/f/+h14S6WNDD3bQbpDTGJIPOdJmhKNab+vq2pLuwie4n+wxUKj1/RdCKojoRCnVIIQZ5SmFokEcuLLJSzFgqSsVAs0wplOiXC9toHM+Z5
vT8+HLfvTxYK7Yhpuz8u3u0e+4Hn0SRJPJ2O/bgOQdFKnoEi0SWQKJcxSCRlcChJDA5fdYXS9EyaXSDNzqR5uCFoXpifCXcmD6NMuHND4t1x
8fPL7vk5fA/ihvsGnp93sEmrkRAwPg5F+CQdYxDCvsLWq/nz++Ph48IYCsJT3LeV6At+MAPxVElMJDHI0GPE8/6d3SPvHMSlTyCZL8pcn3ba
P5mEisPz3s6QHPicL8d/u/v1dHha7E1Y24kXrPQb0777i7388Hj45P5gf6HuF+p/cXvU7R7+uvjpcPrgV+glrC1KXFGXLpPeXdf4wwb+cA/X
N/YKC94SVukkLrJLDTo06NCoA4bZ9vrGXkGHgmUshSvuyh2C4a5r/GEDf7iH6xt7RR2wfKNw4V0R0EFABy67KwI6COggXgcFHRR1UNBBQQdF
HTCqtNc39oo6GOhgqIOBDgY6GOqAkZ+9vrFX1MFBB0cdHHRw0MFRBwcdHHRwr6MDHR3q6EBHBzo61NGBjg50dF4HvMFRAnUI0CFAh0AdAnQI
0CG8DliQV/iCB/LkKdAJ4IcN/OEerm/sFXVAnCqMU2B8UGB8wA8b+MM9XN/YK+qAOFUYp3Cclruu8YcN/OEerm/sFXRoiFONcQqHtbjrGn/Y
wB/u4frGXlEHxKnGOIWjANx1jT9s4A/3cH1jr8Mboh7rbsw2Ig72EmOd/oa3P/i79EOS3atl9xZufzXdENtC4O45NRiUS9zn137M33EzueO6
6o79oMF0bwDE0VUFYWdl39pp2T1+Ddk00GNj54vdKHaItm9LTTENOcgbQIsMkMumBvjtjqmMr7i//nblZ+nffP3tlN/h+kRn11s/Z/9HX1F+
xj0uZ6pNBDaZyeb7w8tTZBv1uTrkJm/sGsYBbunV9fA3tkuHbsixHOiEsoKjh6hiNV8fTmOr+lhFbvoq8s+w2OGXBfC+b8+PgHBdKR22zh9N
JSRJyzBcb0AhhkI0LcSnQjgdlCwt1E2FOhTiaSGRWA5Zx6s59t55U1bN66bVfP8FqnldUc3rmmpe11Tzuqaa1zPV/CbixqCb+P2od8LhJPYd
Ug0oNADO4amfzv08Osvh+937fSKVwI1NHbuIytjmHh4evjob/abQTJeBjm4KOvoLgI6uAB1dAzq6BnR0DejoGdCJhcA6DIHxPCd+Ak9RCKyb
hsD9FwiBdUUIrGtCYF0TAuuaEFjPhMCbiBvTgKQngKSbAJKhqVKY6iYASYeANEylE4CklkWApJYtASlm++cCklpeDkhW5lJAskKXApIVuhSQ
rFAGkKIhsA5DYLxokgCkkhBYNw2B+y8QAuuKEFjXhMC6JgTWNSGwngmBNxE3JgEJF7oQkNSyDSARoPLaTzFAcnHz1dm6XAqQSBkgkaaARL4A
IJEKQCI1gERqAInUABKZASQSB6QhBMYrsClAImWARJoCEvkCgEQqAInUABKpASRSA0hkBpBIMSCRCSCRNoBEgX9Po3tKeOj46myRPwVItAyQ
aFNAol8AkGgFINEaQKI1gERrAInOABJNABIJAWl4nZMCJFoGSLQpINEvAEi0ApBoDSDRGkCiNYBEZwCJFgMSnQASbQNIDDbNoNG9YDx0fHX2
xjAFSKwMkFhTQGJfAJBYBSCxGkBiNYDEagCJzQASSwASDQFpeDecAiRWBkisKSCxLwBIrAKQWA0gsRpAYjWAxGYAiRUDEpsAEmsDSBx2uqHR
DZw8dHx1ln6QAiReBki8KSDxLwBIvAKQeA0g8RpA4jWAxGcAiScAiYWANCSapACJlwESbwpI/AsAEq8AJF4DSLwGkHgNIPEZQOLFgMQngMTb
AFJ3dSMh1ygBSDwEpCGXKQVIXRkgdU0BqfsCgNRVAFJXA0hdDSB1NYDUzQBSlwAkHgLSkLWWAqSuDJC6poDUfQFA6ioAqasBpK4GkLoaQOpm
AKkrBqRuAkhdG0By5yLfuk9RQOpCQBoSI1OAJMoASTQFJPEFAElUAJKoASRRA0iiBpDEDCCJBCB1ISANKbApQBJlgCSaApL4AoAkKgBJ1ACS
qAEkUQNIYgaQRDEgiQkgiTaAZDZVhSzoBCCJEJCGLOsUIMkyQJJNAUl+AUCSFYAkawBJ1gCSrAEkOQNIMgFIIgSkIZ8+BUiyDJBkU0CSXwCQ
ZAUgyRpAkjWAJGsASc4AkiwGJDkBJNkGkJTL5b91H6OIJENEGjgbKUQqS8dWTdOx1RdIx1YV6diqJh1b1aRjq5p0bDWTjh0NgXUYAmN2TgqR
ylK1VdNUbfUFUrVVRaq2qknVVjWp2qomVVvNpGqr4lRtNUnVVm1StZVJ1SbA0EogUpirHTDAUohUlqutmuZqqy+Qq60qcrVVTa62qsnVVjW5
2momV1slcrVVmKsdcP1SiFSWq62a5mqrL5CrrSpytVVNrraqydVWNbnaaiZXWxXnaqtJrrZqk6utDd+RAt8zgUhhsnbAJ00gki5L1tZNk7X1
F0jW1hXJ2romWVvXJGvrmmRtPZOsrRPJ2ipM1g6YwwlE0mXJ2rppsrb+AsnauiJZW9cka+uaZG1dk6ytZ5K1dXGytp4ka+s2ydqa9IjEkL4d
RSQdZmsH7PQUIpVla+um2dr6C2Rr64psbV2Tra1rsrV1Tba2nsnW1olsbR1mawf7EKQQqSxbWzfN1tZfIFtbV2Rr65psbV2Tra1rsrX1TLa2
Ls7W1pNsbf3Z2dqwC5MNgtXu+cEc8/T8n//xPxbHl8cdHBDy89Piwe4S8LzYPy1Ovx4Wz7t/fdn5DepuCVt2o4PJN2bXntdmj7luegzzOl74
tvfi+dnlbClGZ4ujXhbTGil6GylqtMrRCeGolXYRrZGit+ak9S6iVo1O+fZOEDG9kbK9XhFTq0cndaNaGdMaKXrrduqbaiXL0WHboxqbqo2V
vT0/2Z0RPNN6tyAajrXff/zUB9JdKhbSIqt4RNjjKLwAGd8jFhdpgVU8Ouze8V6Aju8Qi5G0wCoiYO4gQgE2vkMsWtICq1h8mVvIUIKPbxEL
nbTAKhYV5hYqlOjGt4iGUVJgNQom3AjMngn1egRAkQ1u7UFqtzOlmD1K7bXZpet5/1N/R79d19fffx8tb/f3uaC83aULHj9nBxvKraLlRmed
Y7O8+tP2+eSe0Xz74df96cEew3KFjTEocTuUMB+/75Ec9wpz2IuAfQfXFVwRmzdwvYcrbHrkIBZR+Q6uK7giBG/geg9XLyxBWIKwBGEJwhKE
JQjLUFiBsAJhBcIKhBUIKxBWobAGYQ3CGoQ1CGsQ1iCsA2HiNoty1zu4ruCK2LiB6z1c3Yjpn3ywB7Exqqm7oabugrgYlVkNZVbT2nTnbMH1
Dq4ruCK6buB6D1f/ZByEOQhzEOYgzEGYgzAPhSGO4KANd13BFTFxA9d7uHphiCMCcUQgjgjEEYE4IhBHJIwjAnEEB2K46wquCGQbuN7D1QtD
HBGIIwJxRCCOCMQRgTgi4ZnzDpLGQ7Uf/us306PGhzYlgghfBUGrfQilBtZ67jb3QRMVQYO5D9qA9hEZvw07OwDw/xh271kuTocF7OqcOp2O
nR3Cl1KgUwpogT99VPMgxlZB2EhfiakHZQX+9I2EByF7H0Sh9DERn9mbGnE7YNlPMOABlE2dswFYbLf06v8xtn19/63/IT75nip0gmeTS1vM
GbHJGrFOGbFOGnFfZoTrNdz2PfYT8z4RWZ8IMAc7qZFfRNIvmRyhfwg6LacUdlIz87Rl9GjIdWjzJmvzOrR5M7F5nbT5ft7mTdCxFtjsulq3
P4n71KHHZdbjMvS4mHhcJj0u5z0uveeLPN5rdPMrGA7kXC5Dl4uJy2XS5XLe5dK7vsjlCnZgsJ/ckBwGKjmfq9DncuJzlfS5mve58r4v8rk5
d9u7XGVdrkKXy4nL0xCs5l2uvOuLXK6BY24/Se9xnfW4Dj2uJh7XSY/reY9r7/kij2u30TmOPHMe16HH1cTjOulxPe9x7T1f4vF+JOFItPaT
mxTCmDjjcjMiHlyuxy5PDE5WSaWhy3FMvtRFLjcalzhYz/h7MHgzMXidG03NGbwZJgslBrvhPYwnzKdgPEFY1uEsMZ5InCi4OlOYGk+YYn48
kTFinTJinTTivswIN2+B8YT55McTicMM/zhMcnwQEjYJQp70C58PQu7nXkVByIPxRMbmdWjzZmLzOmnz/bzNm2Bqx8risMPxBOmC8QTJjmpJ
F3qcTzyeHNmSbt7jnfd8kce9zZuszevQ5s3E5nXS5vt5mzfBfJiXeVzgcMJ88qMJkh0zk3DMTCZjZpIcM5P5MbOfqJeNmY3GV344QbKDZhIO
mslk0EySg2YyP2j2qwhlg2Zz+CfHlYVhOEGyg2YSDprJZNBMkoNmMj9o9ssbZYNmo/GVH0+Q7KCZhINmMhk0k+SgmcwPmv3aS9mg2Rx52uF6
zM0wnMiOmUk4ZiaTMTNJjpnJ/JjZLwqVjZmJ8sOJ7ICZhANmMhkwp9csyPyA2a9WzRqMr/ns5vR/29plxu4Pyr7g+zty3fdHi+27X8yZU4ut
OYXv1wMsdNujVhgV0aNWlkXnTzEqo+dPFRwfBfIqdt6KKBbXwemJtMucnggvHtzjzpxW5Z4qflqVszh+WpUzp/C0KmZPhi07rYoxcsFpVYzR
otOqoLBdZ3aHki2270+7o/W1efRIYTO4+O64e9g/7xbryFmHjNnO0J7o6N+rmCp7jqozlfH606fj4W/7j+ZYlLhKuwZo7mmPVhm/T3GHLZhq
vSFwtBSjIn3elq3b+HlbRs5BD02lLBvpm1edv1HuDCsbanXHbTE4G9ufYWVNG59hBX9KHrdlHuJGeEtVM0t/395Se+ws7a6hDSUPtmLu7PPh
HCp7+7ehIedgy5bpg62YO+k6rjC1Ms7IRRaqeQtpxkJ3OHJcYdJCVmyhc/+shTwXPoz58Hk1JLcxd366ixRXCqIgOKDCHHhkXoU9p7pK1s0+
yj9HngfSjPJeisLEV1d432mYT4wfqZK5Q6cdbKJl/kDOh4fdp9MokcccEJlJ5KGjHp5IPNr4cbd9Zw5ZC19kY/fOu1T3XtS/8/j5kqq0g+bR
4yUvkFexE9W6rlQ8HB8sxdzpyqwzffJ36EZ/sNlSjg5DM6joJUzP/O3u520o8Wr5Bz4+Cs2J4CDEHwj8ZHraT5P7WcGwm7SV8N1fTGduD5yO
9KTWz66Ie9yz7AQenKQJZ5BGFekhKSpTzDrq77f/ZZEdDFjn4GHVm/8WVWSC+u9/+i+L2WFAZwYqf//wXxbRoQCUsQlB/vS5kS+/8FFtrIM3
3x0cxeX+sILrGn/YwB/u4frGXuEddgcvwDuJOuD9ZwdvwDuJOuCNZSdBh/Q64D14p1AHvJvu4EV4p1AHvE3uFOhQXgekVXQadcB77Q7yKjqN
OuBNdKdBBx7FxQRkVwg4isv9YQXXNf6wgT/cw/WNvaIOAjoI6iCgg4AOgjoI6CCgg3gdFHRQ1EFBBwUdFHVQ0EFBB/U6IBlDMNQB760FZGMI
hjrgTbNgoIN5HZCTITjqgHfeApIyBEcd8JZacNDBvQ5IzRAd6oD35QJyM0SHOuANt+hAR+d1QJwKjFMBcSogTgXGqYA4FRCnwsepgDgVGKcC
4lRAnAqMUwFxKiBOhY9TAXEqME4FxKmAOBUYpwLiVECcCh+nAuJUYJwKiFMBcSowTuH0LHd9Y6/+qDaDxzcEj0dnvJs/rc3KB6e1MZeMfX7u
VmoiYc6wdt0gIPxMEoPvyrFPxr7VInvqJnJ0k/h+BFYv5pFDnzm9c+yOiVuadZ8O75g5RhduG4zbuA6ck9BuZwp9Rw5dVXrYzFVau0xo75ZW
u7yGHi53mtsfh9vA0BcGwxze6E1Hw3w8GnbmREbD/nzwhIM7c+SeGV9ABzvn4H+O+MEl1PuqjA5pO5oYHQ9x49a77MxvPMfm6Tm2rVowHQ6O
HwgEFNf+uMgOtzuWHW5zOZnOlg+1r2EUMXt44hgA1hcCgBsuwAvAyaHdOA6NVr6Yb8JOY20TXkVuMkv4wAY7Ici4gU2C8IHNMCqTInxguEaF
eJKJE3UxiR5nV+Ti9We5+L6Zi9cVLl7XuHg94+I3kUdKMV38cBdbUtdkCydmj5eH0XOUegd19tXZ6DyFtLKsscnPamyyWWOTFY1N1jQ2OdPY
4tsnBe4fz4HitLci968/y/33zdy/rnD/usb96xn3v4k8UrohyklDlG0aosKUgk4lGqIMG+IwxU01RFXWENVnNUTVrCGqioaoahqimmmIKtEQ
ZdgQh4WEVENUZQ1RfVZDVM0aoqpoiKqmIaqZhqiKG6KaNETVpiFqzDTpdKIhqrAhDutEqYaoyxqi/qyGqJs1RF3REHVNQ9QzDVEnGqIKG+Kw
GpdqiLqsIerPaoi6WUPUFQ1R1zREPdMQdXFD1JOG2GSjGrOgCflHYploiDpsiMNia6IhimVRQxTLz2mIYtmqIYrl5Q1RLCsaoljmG6JYJhqi
DhvisKSdaIgl7l9/lvvvm7l/XeH+dY371zPufxN5pGRDFOP9Wez3Fg2RYFaaiG/PAnX21dkbi1RDJGUNkXxWQyTNGiKpaIikpiGSmYYY3xol
cP/4vVCqIZKyhkg+qyGSZg2RVDREUtMQyUxDJMUNkUwaImnTECkckWQ/RRsiCRvi8Nov1RBpWUOkn9UQabOGSCsaIq1piHSmIdJEQyRhQxxe
rqYaIi1riPSzGiJt1hBpRUOkNQ2RzjREWtwQ6aQh0jYNkcHRQPZTtCHSsCEO785TDZGVNUT2WQ2RNWuIrKIhspqGyGYaIks0RBo2xCFDIdUQ
WVlDZJ/VEFmzhsgqGiKraYhspiGy4obIJg2RtWmIHI7EsZ+iDZGFDXFIQEk1RF7WEPlnNUTerCHyiobIaxoin2mIPNEQWdgQhzSfVEPkZQ2R
f1ZD5M0aIq9oiLymIfKZhsiLGyKfNETepiF2cBSM/RRtiDxsiEMWV6ohdmUNsfushtg1a4hdRUPsahpiN9MQu0RD5GFDHHLlUg2xK2uI3Wc1
xK5ZQ+wqGmJX0xC7mYbYFTfEbtIQuzYNUeARKPZjtCV2YUscciFTLbEsfUZ8VvqMaJY+IyrSZ0RN+oyYSZ8RItESu7AlDhmnqZZYllojPiu1
RjRLrREVqTWiJrVGzKTWiOLUGjFJrRFtUmuExKM/7MdoSwxza4KM4lRLLMutEZ+VWyOa5daIitwaUZNbI2Zya0Qit0aEuTVB3naqJZbl1ojP
yq0RzXJrREVujajJrREzuTWiOLdGTHJrRJvcGqHwyAv7MdoSw+SaIC8/1RLLkmvEZyXXiGbJNaIiuUbUJNeImeQakUiuEWFyTcB+SLXEsuQa
8VnJNaJZco2oSK4RNck1Yia5RhQn14hJco1ok1wjNB71YD9GW2KYXROwW1ItsSy7RnxWdo1oll0jKrJrRE12jZjJrhGJ7BoRZtcEHKJUSyzL
rhGflV0jmmXXiIrsGlGTXSNmsmtEcXaNmGTXCN3qiAPLwjs+n379sH/cLdZPP/fFd0fDiTYU6YfD0/Pp+PJg+J7my+m4fTghQVrKGEHabPFQ
xpCWKsqQ5jEFcZKy1FGOtC7XoJYxlnShLDmT5X3l0wvuTks3YYHyprb+ZO517L05EnL86tMOt0JBCUuE3P/8YRBhY351IIIka1uxfz6+2z9t
j7+dsYEdX1iWkaJlGSnaVkOWEG2d7XZHOTpadHRfFOtRMOvwcno0UBMpxQarMqX4cBpFppSZvP+4O360u8aAbYvT4WS8HSkuwipc/Lz9FC0l
R9WWLKZKdoGxJ3d9uzstvvtLhPjtDlLK7xHTB8QNtGuIjyluJQlfvjOQ0ncG/3TltlkY9wUS+gAJG05J2DpUwX6WCl6hj4Vyhd/a/Z+W5O1n
3tHv7GI2Hnh/eHl6V/L3cIAizfa3PPBgjt7pPBUQDxUN9CRu0HcliHvQ7tIMT6nSN9CJGyi3TahrqwX0TnlG75QReud09x61DPbEGTMjTaXE
mJH3YHRY60OPDr9W8UWVOZKMDj5VUcroec39c8S7bhiAtn/z+v8eHgq8NK2O4YnixtFg5x9Fz0h6ro4jciyUY+dyOiHHjRy7BmAcO+Kbr789
e57zEZwaL4sjqkeLiqSrw0BWNOpv/5Y7KMmSJSkO0LAoj5QaHiHxbPJzDObFBvMig3mBwWezwClAYm+K/SX2iKjV2xNVn5gSBL0ADoAuQvTo
zRKHFyIUKV1NasZRst0c5eX4fvuwW3zsgf60+PTYf/646z993D586AfNcCyY3WJoPewiZI/rcYOzh8PzaTo+/m67f2e2njntP+7cFjUwcLMH
+MBI8Hn7Sz8g78c7Ojw36fVpsetv7YeWIMntoT5/2r/fmc2KsLAZxjybwdPz7vjL/mHnC9ttWx6OZnzRhYatDo+P/chna5/2D754OGAlc+NV
vjwbrxKWHa/y5fl4lfDZAat18g/OS4ndcqw/YUOdRBnnubnhlHOZeahhODVSQvEJEr8bn3z9dNodPx0e+5uE2+2Ed+Fuy6qHU+L3bn7YZs5l
CYZtZ8e0bFwrdCZD5ASdsU6SKMxJLC4WwbXnbR1rxcVYVI25n31N6Vwf33jQbyumAQ/g2JWvPNwZ2eSWB+72zgvXUHuRG32HnmBJTwTf7RO9
Da2J3NX2z+QaQiJ3T97snrZvJ+wa4iwKikNv5CLZ2fd2gpDv/uXFNE/TBt0uhr8fHBQuuLyaPANze1Rgnb86v1Fi+xOj4sY2doj+sfHfv/5x
PbgJATJ0l7p6m4k212IyvQTqdc5A+a+ffunR5pKewp3iuFv88Ot+++R2kpWd3Ur2+fD+9Ov2uMM9ZaGH4O6YqukyiuzKVlG422n9bBWFFa9C
cNLFVlEo7YoViLBXoPN7ybpnntlL1j1ZfC9ZZ3N8L1lnTuFestxtzly0lywn6oK9ZLk94KxwL1lOl+V7yXJKZlZLOKXle8lyykq6PcpnOxxT
rTcS93jlhKU3k7WVG9/ohtv99yEwE2BhdvPHEIdQSe+yyQmr3U6WEz7epJXjQQ3DkjH8KblJK7db7dPBLV0zW3/f3lZhUZheQ0NKrlJwd/TC
sLsqd2cvBIacQzCR6VUJTkRaYZdSqC6ysJu3UOcsVGmFKQvpsthC5/45CynJhQ9dxjaU5aQLt9AypS7fUNaAytyj/HPkeYYNZTNeYukNZS2Y
TcI8vcOVwalcN0/J1WBZ/YTQHj172h5PL5/6zsB08++P+75jfL5evN9+3D/+ZneM/2n79Ffs5t3W4q6Q/dGVm04IXz8/v3zse1q7nNj3Ag/b
T3uzlAxdLew5/vTXxeNh++ROlA1nbbufTr4otydm9hPDyS3iUzu7/fjty/7Rbohr97s/HPrB3zWhBRNDux/5Dx/M8KbvRx52u3fPwWuU1+/e
7c0rpB7Gdv/6sj/95sXs5qvH/S+m29nbwdbhGEr2Y4TT/qmfBD3tfl0cfn3aHZ+9rF38HrvLmIuifz7uf94Pt1x8ODy+C8Vt9+zqyviy7yiP
blvTYHJ+PJkudNPfeWdq8+GvwxDG1Wd/195dsV6V4bDufM3dVU1v+u70HPu1sxP47U/7PvT2u2gRAUv6v/ZGR+9gX+FYfy327xdb56ZEt212
0R7miTy+qTZMABjMFRl20iyx46ApcUNCtSnqi/emC1qQ7lJq+dhYnjLW10GRVrOPJR2miSye+jxo1ClFAtbJeWyTbF/59zlbpFchE1ZIuKZm
gkzZHb2coTdLRC0ZoBa1qHXa9YF/3v4cZNm38p8NWXb75ACy0ohld1AuRyy7k3I1YtkdlqeIZbcyXc7jlt17OYJbpAS47HbM9cBld2quAC6Q
ttvdOsXPvWIzXMB3yM4bvdzD4eOn7dNvA9i5SEiDnd9sPAJFtlaTYNctZ8EONgpPg52tjTzYQUF78jOE6c/HQ98Mns0zn8923HbYLjr6sljF
022xAUD56P0o5zIDoJDqwjkuWHSp5TGuxlpVBj+9Vo1alymteqxVZ/CTq1KtZs/XED+7+D4fXmPHU4oIbCiMikgcRbnbaiRjEfWLi12cYu3i
xjXIhA5mYdRFzpkZOMjtUkBudkMFC6a9FIzLu85bklBhDk/+Q4cAbrz3zfZfDsfF+rEfoB73DxbF4U1mH8y7HabncDEMQJiehUPLBrLr479s
f3o07ZDKeaHObvX+q20fT337MH0DnRcTbmVk39v7bvHz4WCgVyg2LygBvD6ZNy+9TEk34TbFRqHFu92nP1xd8wnQPzy8fHyxy/FeTAe9i4Fn
WdCpyFGX5G5Fupk72fOnyrs9e5jFd9vfoJpINy/BLJj16AldsCyQsbOHQ/8UMNFYlphmw/nw8ePhyQHreZfqMPXBiHkpe0iDOc7haN5MXbOZ
m0gbqaft3qxI7rbHJ6ggRkjGQuzKXLN4OR5NMGxH3VLYo7mt5X3UPO2iS5QinDQ9J0sJ8OWr0+74MXdT82g/mtShSaGgZ7LhjPY/nnecI316
tnO1EYtVdjr0A4WIHhuhroP9z//4HzgWiiijwSpmkLM0mW8YxriDJKiQ2R3codagWhB5HJQkVrIMG9ZBGFTneTeCiOJAIqHGHBZPvZouoca9
nDLeTKgxB1Y6hIOISPe6QMzkAt6yG/cntEp3DKZXK6Nv4jhwrrlIzdVMTjgPet1Ebr2rYIcoCUUmt1sO4wChExbBOECmxgFyibPHawjTsR5Y
dpIQBzL1ZJKMhjuSxO2R8PZHypQeCvZcQ6Cnx2JAXeA2aRdumlA6rJc7XwxDH/ds4+/u+FNn5Q3AHY4M7CD79m7x9dPDH+yY4M8Pp8NP/dD1
p8Phr3/d7T6ZDqmHjKOFATdCUN0wQpgHd5u5OB4hFAjZKefLp0+P9r4lt1G+NxQFpcNe+upaz0vYfMeh+yx4Bk0iE9gZEZsn0Xe4P29/3mEf
OCNiO2mHwHy+f9YGJP78aWc6v8UResOi0YB2fVY//fPVQuaFbKL+cdfPhxfP28cd5DnPCLme2vSzDw99F/DOuXtGSAURs3h5tk81L6VdrR77
XxeftvteSBUMBmwL6FvKols8BLPXsO+zYe+KDA6LFJNQjCxdEjA2kkhRhUW73tTf0uU0lGMke2sb0VAu9RQ2hu8eD892qSQ1trBhi6Ues+MG
G67f7/ph/0v0haZ2+St9gD4nrO7sEsrh/f4UUy8CS5LjDRtg98lxhkk4ZB76VaLvVtCF6NQ0ziQj0kFNnIrtAiCrRo6sSSztKQFqUh2agsMp
QU2io9bQn+lUf2YS9PSgRsdn2d6a1PDIpN4NvtHLhBp0cWrVVI9ydDTJJ1NCn62XV+jKt/gU3kf+KRM3pNi3XkPgp8djCsYqmlx54YTWvj/n
fpCgz7JrbVhHBXk4utC8YESspa8a79uEVd1wwqv9EqsiDUNEnRqQaQHZ0NfQPtNLXBoG61YX3DShVLrwuYbWnB5UaUghsr4HCxI6FT6u88qN
GoZJNpk0soCyf3o4fNz1E6B+Xu6WFuwIqVva4cvWArTsmJjrh7qlTffcuU61oLidNxye7WotLoQsl7MrLx1Z2uP6Hh/tsIeqbl6C2Lyuj2bZ
5YQn+Mmu4FYUExZNKtS1mn8qm93z4/ZvkO0yHOm4Nlr67mexNauqD7uwL3a+nvQoA9Y7z047lPB37ZJiTv19XXVGClm3fe0quy8YVURwuTmi
xfctxtobjAiwPgbE7qlcYETD1fxwA6ECjznb9iFs4HGwbl1VvU3cRdteQ/rbxAHfmXufMZcYwFcIVfbrmApgqA3LPyx91sRgbGq/NWP+DUQi
VEDcNrfka+6Z0NOjuAtPuN9NH3rY8u0+qH2Dse19+9NPx90ve5t+iytI563f5gpA66cdFR2G/V8+HB53i5en/enZB71Nubr78/0PfSVppUm2
rE/5O3yC0zTtgqvIS7kMrE8m8QvaL+lEVqIbNd1ltqyYNFrzvJlmC1LwAv/JeHJ9+2P/FLxLPAU2dOvW++Ph+dm8eQvGf8Hw0Llzffv1j6vX
kTZqHWh+jf1mR563Py7eHw8fhynvebnOPXD07iKNAVDCHnT/0QzKTWImuvi8nIGt/2qHsZ9CN0VBxeT2uEADP8UGrB2ksBgXxduBSdRxMQie
jDYnr4al1DCzgiZAC0tooaCFp7TYoY24hqqJK2GgpEsp6eBNiv10thCEte7COKHCZrZ534qEJfwKb5NQY0YsJsQhCPLPkzgVvDs7VP4fvMDo
3VJHRToJybJz3JrPu5dnG+Z4rrWb5j3YZfZnnGQirDHhl33MeXmz3TmT04WfrkRKuQOFX44whSQFqyCdzcr5enibVCTEgT3s5v0lbyo6Prxz
IV1JefvS5XH7hDQeVnQX5qWet4+/BGtBc4LcCz5aJg8dM3l8OYNhr38eUX3Wj9tPz5CrPRQU4zdntOih7RY4tyvfJZD5DsG+4P32cNoFYVdU
h9rl4ZllIutiM+KWRGiRl7P5A8NKW8ljdQRfbb0zySfXRJYIuYyP3fvd8bgrjTKbb+BervQRU2QbD15uzcYm9qiuRUffaQVdkUu2s0G1dbn5
P/xpFev9bNOFgsHryohG7QuaZebFL9vH6NjdNtDhZZopGytFRqXyt7YNMvVOLSzHZl+pudY26Mq/VHNtbv5lmGtymRd1YVHpgn8C1+fl7Fz/
cbv/6PKxIvceBhMm/wzxHYJkfmbhIgliBVEccdlBbWIQb3LVuuBu8jzjwY9gOAwaOCQRmhpIaDWzo2Ghxn6Pdf9MhjxkV6MOH1Pm6oliHR9s
cXqFN44r4stRwor9HuvaufAJ0kH/brebyVvKySiP0n6PWur2rrNVFFdEYQESFWXyPF1jdH55O6OWTRzAoq/YXGi52yYUmTe2oCO+BbRDewfh
CR0dZv10Z4eRx+IdUoAAqS3+pqrBrAKH1SDSq1UOde4hrsGYhFrpeYIdlzmV0DIxb6zjOqVShWubXfwo8elqagcZZBP9hQ/RNx7orKGW/DtX
V1k32MeCz8P3msb3Nywsz33A40iXubcBv/SjjrvD8dPBzZntaPfD4bj/t8OTBfgeEvsip/2D/bJ9/O15jy87O3sAQHx++/qTm8adDv0cLVxA
Mne/JZ30G/387/+1oEszR6AsXHHD3ntasMPtgEYFjUY6HlIPise7H3nF8fIdvCM918/CYfSgfTJq8epjxTv3Ci2inA/D7cUOVuSCe9DYHTIy
3eS9sL+PgDH6rHcmBbtoQaNRjtJ1fMrwcAPVRW+Ql+vOdn3CG9r1ZruCFDyDit3irGQHqXTnOgksNA0qGYlF47Sg8bOIamTuXbJpVeZ1m6ue
sEZFTH1OyrrErMWd3StckhpuIWM3iBQ1Ec/DojgEts3bZhkvHuwZ8mc5vZ3NgnEuThbh6LJkiW701Hamki48XkZKlzPxZRxh9SVykjubM2N8
kC+lJ6tr/q7jUWLvNhhxwr1BueWCOQH4sPgdWge3dEbgl9utQVlbD68BAj1mwnUF17W5/s5uYQcf7vGD298OkA4REpFvBVcjT1GeojwdyTOQ
hw5dMpBnIM9QnqE8G8lzkIcRpOQgz0GeozxHeT6S70C+A/kO5DuQ71C+Q/luJC9AHrp7KUBegLxAeYHyYiQvQR66cylBXoK8RHmJ8nIkr0Ae
Bv5SgbwCeYXyCuXVSF6DPEwYpAZ5DfIa5TXK61De4iAiJ+LiCq5rcwV59+EeP3h5iD8F8acg/hTEn8L4Uxh/ahR/CuJPQfwpiD8F8acw/hTG
nxrFn4L4UxB/CuJPQfwpjD+F8adG8acg/hTEn4L4UxB/CuNPYfypUfwpiD945e6uK7gaeYw/hfGnRvGnIP7gzb+7ruBq5DH+FMafGsWfgviD
dAh3XcHVyGP8KYw/NYo/BfEHL93ddQVXI4/xpzD+FMSf2Vji32GkF6z0Ts4JczEY3XWqm2SiunBLFOXnRUmiaHdelCWKivOiKlF0PFdwEZ0o
qqb7bqWLjmfBGPiRXXw7l0kJ5GGzmPwWcf8GBscA/7CHGvYC0blr0GtEd6o9F3Ss3j8OnU1k2zHgWazG+qN72J7f4KugH3N4Fl/KjwreBR1g
VND1dDcD33hYXX+L/d8NH+ZE5isM9aE3jPtx6D0TfqRZP9I5Pwb6E36kCT/SOT/ShB/pnB/Z4MfhzcFbHAWMpprmuwrcyBJuHAYRCTeyrBvZ
nBsD/Qk3soQb2ZwbWcKNbM6NfHDjdKKG3uQ+BciNjDCfbYXiEVcO46mEK3nWlXzOlYH+hCt5wpV8zpU84Uo+58ougMbxqvxbHBzOLE2FyEMn
VZ9copIlK14el+gkMOJqVxG1r4KhrXuaRNV22art5qo20J+o2i5Rtd1c1XaJqu3mqlYMVWtfH77F0foIrYOvKxSKOHAY6yccKLIOFHMODPQn
HCgSDhRzDhQJB4o5B8rBgZEVFfRnXwqWYmASM+zEukIlEYcOk5+EQ2XWoXLOoYH+hENlwqFyzqEy4VA551AVROT0fdhbnMudr6aHtZxIEo4L
hrUcFVxFBF8Fs0lnUaKCVLaC1FwFBfoTFaQSFaTmKkglKkjNVZAeKmj0IvIt3jBeOV3OVXcJwRDDVKpyEq+6gql7onJ0tnL0XOUE+hOVoxOV
o+cqRycqR89UjtvM2v3dZfq9xeWHG1iohVWIm26Yxqhl3IPB4kXcg4m9s/84rHlkPRjqj3vw7AZfBcspScvuE4J3o3WYhAfDeaBJf3yL6y83
sCwNyzA3sPgMqzFxBw6rNwkHZueBam4eGOpPODAxD/SSSQcm5oF+ISrpwGAe6NZtP26PP++f0JE0ekTOUKOpV6GKZoL0LiW4yggOS2OJyslO
LtXc5DLUn6icxOTSSyYrJzG59Kt8ycoJJpdn7zqwhswkk/q8Y/fVvvuAhb+4N4eFwoQ3s3NMNTfHDPUnvJmYY3rJpDcTc0y/5pn0Jo95079s
hXXPeLjTnLvuEoJhFbNUuKcEh5XYRAVlZ65qbuYa6k9UUGLm6iWTFZSYufpF5WQFdeFaCiQ1v8UF5RvpY7z/Yt/DwdJy3IHDUnTCgdn5oZqb
H4b6Ew5MzA+9ZNKBifmhX1VPOlCMVlFGuQSwrB4Pb57z1V1CMKzSLhXeKcFhoT9RO9nJp5qbfIb6E7WTmHx6yWTtJCaf/p1FsnaCyafJ/H+L
ryrOM7aCVyAilbAUFbybE1xFBF8FL0ucRYk6yc5f1dz8NdSfqJPE/NVLJuskMX/174GSdRLMXwPGxVt8CxRvLiLnqLuEYBgiqZlrUnB4L5Wo
muzMVc3NXEP9iapJzFy9ZLJqEjNX/4otIoiJV9wnML963v/bbrzTlM2/gk3qzAqOS6f+J5PnIdyZAkMqFHE5MpMcj7Ni1KVWTbJGhN2X30TH
8SwHirgcqDPFaQnq0oPO7sEjSVBkvI+A1x4rSyG/6kxxh0vqv5nE5sBwFtEcL0yt+840y3HiE4k82d15sZQDVHQ/xXEFnivPSlGXUjW9lSUs
4iYcww36UDzTHyuaeADLVLUcgm1oto4ojZR0Ss90DntnPVlWQ67yEoWpDdEzzaam1e8WPx3M9pperewieiNFaSQyjVYZ8hRgF65Be6wGcyI0
ImLuoqYbfeVbY7I8jZQ3+t12Hvt3r/a9wMvx0+NLGIexO6QlaESiv4flv53tI5Zv91kZ8yxaRnLT7FYXRimCpU1fPU/dspteGEVz5STqM4g7
KhUSFbRCdfliGrVNd+yyvwt7MIZVE9nRa5pFRqBsOouMhFlkNJ5F5roF34vAdQXXtbm6LBD4cI8fIIvEoT/2G9gbrOBq5BnKM5RnI3kO8hzk
OchzkOcoz1Gej+Q7kO9AvgP5DuQ7lO9QvhvJC5AXIC9AXoC8QHmB8mIkL0FegrwEeQnyEuUlysuRvAJ5BfIK5BXIK5RXKK9G8hrkNchrkNcg
r1Feo3yYBSaIW9wSQHB31xVc1+YK8gSywOCDlycgT0CegDwBeYLyBOXJSB7ij0D8EYg/AvFHMP4Ixh8ZxR+B+CMQfwTij0D8EYw/gvFHRvFH
IP4IxB+B+CMQfwTjj2D8kVH8EYg/AvFHIP4IxB/B+CMYf2QUfwTij0D8EYg/AvFHMP4Ixh8ZxR+B+CMQfwTij0D8EYw/gvFHRvFHIP4IxB+B
+CMQfwTjj2D8kVH8EYg/AvFHIP4IxB/B+CMYf2QUfxTij0L8UYg/CvFHMf4oxh8dxR+F+AOOtbuu4GrkMf4oxh8dxR+F+AN2tbuu4GrkMf4o
xh8dxR+F+AMisruu4GrkMf4oxh9lYRad67QmCWaC0njW2GQzGGdOouhZ2pogIlH0LG0tXTR+jLyHkTjF3fVtsdmex524oOugItlv9s92mgOd
lk2Fw54reqegp4vOK88Fw3mlFc/NK0f6o/PK8xt8FfS9zokJ58UX1X2nTZYp57HxlP84zX6zJXBB3X7h8OZILFnCj0OPn/Ajy/qRzfkx0J/w
I0v4kc35kSX8yOb8yJOZb/Y39f+z97a7keRYluCrOIRFY7cVmen8JoWeWUTKJVftTlblVlZ3zaAQA3gqPDM0qZCi9RHZ2YMB+uf+3n2DeYn5
P4/ST7L2ca4ZXeSl0dw9hAWqG+iiK9J4abw89xrJe8g7aJBulqRJTF6F46SHUaEuqlBPqTCSz6hQMyrUUyrUjAr1lArNC9Zbv+omJfYXyNEU
rjVtmsblNThO+xgNmqIGzZQGI/mMBg2jQTOlQcNo0Exp0JbJbnigTHYb3ZTaHfEldyy2QmzkioZ1gB56lSe7pWK/imbgfW+YobXFobVTQxvJ
Z4bWMkNrp4bWMkNrp4bW5chu3T/rwbW42Dk7RnnjcoRRnisqz00pL5LPKM8xynNTynOM8tyU8nxKdHvJc+seGhi13V/dbhmWWnldjkszRpe+
qEs/pctIPqNLz+jST+nSM7r0U7oMsZdu78x6+m3xN7uazNOoRmgwNKp8xWiAlwyNyi4DM0Dj2pcZoFAcoDA1QJF8ZoACM0BhaoACM0BhYoDE
ssRxs2LJDI4tqeqcqRi5rnzFVaZiPLFnVXCRqbgzOGKCobUjPz84Is/QmnizNVPxfGePhBmciKE1XHz9jvZHzrpNd2ySjK5cCEaB484Ko0BR
VKCYUmAkn1GgYBQophQoGAWKKQVGiz0KGpACZXeNLm0SnWlSH7PcizaWGPUVl3tiarkXy2fUxyz3xNRyTzDLPTG13BPRci8KjpAG1TjHFv2y
j7bK8hoct9YYDRYXemJqoRfLZzTILPTE1EJPMAs9MbXQEzqdY8c3Cr2jzcLpifZgJbLYzfMacbHtyKErzMRaMKvOaKuTGc/iqlNMrTpj+cx4
MqtOMbXqFMyqU0ytOkW06qSwHg2i6VNC0LYtFvErqpRR4LjXyyiwuOgUU4vOWD6jQGbRKaYWnYJZdIqpRaeIj+GkhmDz041hQA033cjf7T4O
qOGmG8yqMdpHZ8amuGoUU6vGWD4zNsyqUUytGgWzahRTq0bhdrZUdqLKNEDDtd/n8R8rqpxR5BhQYBRZXEGKqRVkLJ9RJLOCFFMrSMGsIMXU
ClJEK8jdpFrvKDgybpKOf6yoZkaLY1iF0WJx7Sim1o6xfEaLzNpRTK0dBbN2FFNrRxGvHXf5AaTHMF4YH/2xoroZPY7hJUaPxSWemFrixfIZ
PTJLPDG1xBPMEk9MLfHkMtXjmOkVwbKK+Yd7MeBc2oIKcbER+aEbzPxDMivCKNSXH0tZXBHKqRVhLD8/lpJZEcqpFaFkVoRyakUoRXz1wMtM
eu8odDkGENo/Om4Lgph5TY5BT0aTxaWhnFoaxvIZTTJLQzm1NJTM0lBOLQ1ltDRM7gR9RzHc7GxkAAZzgCdfMRpeyRzgsZJZfEZRZWaAiotP
ObX4jOUzA8QsPuXU4lMyi085tfiUKjtTXJy+GCTFTBltSWXnTMVomiQlN0jM+jYK3TODVFzfyqn1bSyfGSRmfSun1reSWd/KwvqWiMamzwG6
eX/zuF183yyIFuf3fSK7x+uHzccfb9tc2Td3m7vrmzYz9k4iO6t6Wl6bCLu9PbpfITefiIhOKpdSDTfwPz7/+HQ/pii3Ssb16Z5gFZjqY91G
G1q8uLhP9tcZvqQOJs+p9jo+aV7SErXcvbVP9qlnE3EvHmukSZGRpsejVvd30Ss6k0jMPqo68mQi1rxIRTEKNpl3ZZ5W3X3diWybXvvX0Z/T
N848qbpLsxOZ4UXelx16ayKXeVqlpN9GthEJhT1DDX75VDte6XCZ/D2fLbM0HTDm4UayVT6RrPKMdZ+qNfto828hI9UMF4D/TedQ+6u7R0Xk
NFGqo3bNbmjHnuykTu5SK0fYyHCmS1XUrm8YWgmZa7jLo1qokR9h2368/3z/8Et3e2Q/f+7ySo7tJK1M1WFa6r6pu4zxDBU+eUylj7XSNM/g
1qnJs4+r9PFWep84uvXqPz53Phy9LL55uRLTD1tmcItlpjOlOurlwRawvvuPUsdx5pLI9N+d7tPCP6JICnd9vVWapPSP9Ilvbp62H7NPGxL4
I5OoGc9ZkjrxnIs2pZuv93XLorm7/i1zdb5VYzKcB/raDt/ijOgQf5aj5nuZGfo56ZOnn8uYfq4Y+rnGekFj+q9B39Sgb2qib2qib+od+qbG
dBb33PflCmVbn+ibmuibeoe+qTHT0pg4adA3Neibmuibmuibeoc+rLHRiWvw+3KFsq1P9GFN9GG9Qx/W2LjV2IfVoA9r0Ic10Yc10Yf1Dn1Y
Y9aMO8v7coWyrU/0YU30Yb1DH9bYJMCd5H25QtnWJ/qwJvqw3qEPa2wuaOwKaNCHNejDmujDmujDeoc+rLGLorEpokEf1qAPa6IPa6IP6x36
sMHSDtfV9+UK5UVbor4h+rDZoQ8b4M8Afwb4M8CfIfwZwp/ZwZ8B/nC7fV+uULb1CX+G8Gd28GeAP9yK35crlG19wp8h/Jkd/BngzwB/Bvgz
wJ8h/BnCn9nBnwH+DPBngD8D/BnCnyH8mR38GeDPAH8G+DPAnyH8GcKf2cGfAf4M8GeAPwP8GcKfIfyZHfwZ4M8Afwb4M8CfIfwZwp/ZwZ8B
/gzwZ4A/A/wZwp8h/Jkd/FngzwJ/FvizwJ8l/FnCn93BnwX+LPBngT8L/FnCnyX82R38WeDPAn8W+LPAnyX8WcKf3cGfBf4s8GeBPwv8WcKf
JfzZHfxZ4M8Cfxb4s8CfJfxZwp/dwZ8F/izwZ4E/C/xZwp8l/Nkd/FngzwJ/FvizwJ8l/FnCn93BnwX+LPBngT8L/FnCnyX82R38WeDPAn8W
+LPAnyX8WcKffXGJbjt7OevmyJjK7FDx4dpy+yGqTTISqJ58mQE3X6+f5yRNeOZRnUrlHjX5gwFmVFB+K0MxAT0zapSpyASwyBUqwVXM37XW
TyN7H8RUzKfytEjd0w5CfmtMi+zdV92/K9r57f5otykw/8l2Lpov5fesdHHnV0/t/Mby83tWmtn5Lb/Zmql4vjP1Y7Qnc/dedf/c7ddg3nfW
7cpg8pdX3jhZZJRX3JXVU7uysXxGecyu7FCTVR6zKzvMe1nlqZd3XiET6Dua92bNdhhNbjdWqwJAz7mKq0LFcSbODE5xN1ZP7cbG8pnBYXZj
h5rs4DC7scOigh2c9JamNj/tO1pSnDlDq4o2VEori7z+xpUIo78iu0dPsXti+Yz+GHbPUJPVH8PuGRZVrP4ids9Out53tKhqE6XRwuqMCN+a
4fdEizFGhUV+j57i98TyGRUy/J6hJqtCht8zrCtZFVruHqruP3Uu9Ry/ccBOM1/saC3KqK9IwdFTFJxYPqM+hoIz1GTVx1BwhmU1qz73ko69
e5O3TTKN5UL1g4WYYg/Pa8TFdmOGXjChes3MoaJtAWYoiyQgPUUCiuUzQ8mQgIaa7FAyJKBhh4MdSl+8UMxqz3wqVUlX50zF+PPguE8lV3Hc
dGFGp0gu0lPkolg+MzoMuWioyY4OQy4a9o/Y0QmxnxoDRjQ4oaO20R5Sz3NeUbWMCsd9J0aFRV6RnuIVxfIZFTK8oqEmq0KGVzRsoXEqNBGv
6O1Pjav/KsG4WTIY9yV1nTMV43Hljo9wFaONvfwAmSJZyEyRhWL5+QEyDFmIarIDZBiyEO1R8gOUTfTS/TPx9tvfEsscw6wRoz1NRnXFNaKZ
WiPG8hnVMWvEoSa3pjfMGnHYnvWc6kopXrr/ajGX7n4rT7u0eQ2Ou7qMBosLRTO1UIzlMxpkFopDTVaDzEJx2KBmNcgnd+n+m8dMsP0dSH/M
Wi7a1Wb0V1zLmam1XCyf0R+zlhtqsvpj1nLDBj2rPz1xOtvUHBoZLEQWe3heIy62Gzn0gpkJGl3YTevfnhnK4rLSTC0rY/nMUDLLyqEmO5TM
snKIlbBDGV9V8JI+QaPZXlgweGVDW7Erqp3R5BhqYTRZXF2aqdVlLJ/RJLO6HGqymmRWl0PUiNWk3TnPt8MQIUX2K8slhY+wF76iyhlFjjEn
RpHFdaaZWmfG8hlFMuvMoSarSGadOYTPWEW63YtcPrWwJA06ZuvdlPR0zlSMh9Vykzau4hjNY0amuGw0U8vGWD4zMsyycajJjgyzbBwCk+zI
+OKBbJPPCDN6L27VaJgoxeC9uFWj8YWACquCi0zF3cGZWjXG8pnBYVaN5TdbMxXPd6K+zOCEHf+zQx6jAQrR7DpEs2tm5RhFjBk1FleOZmrl
GMtn1MisHIearBqZleMQ/ObUaKOVY44dB1W2jy0pDD4o0jIrvCh0nlekLa7w7NQKL5afV6RlVnhUk1WkZVZ4xALgFSlqjhdbwfiMUNLYOVMx
GuB8xVWm4lcRHaF/I2aMiktJO7WUjOUzY8QsJe3UUtIyS0k7tZS00VLy2+i8sI0uIBh+r+j5jO5Gagaju+Ii0k4tImP5jO6YRaSdWkRaZhFp
pxaRVr38GGbQzRwAGbDAhRwtcwBk4M5wIUfLLFMj8gszQsVlqp1apsbymRFilql2aplqmWWqnVqmWl0+6tr+d42Y2fB7RfUyOhwJQIwOi+tD
O7U+jOUzOmTWh3ZqfWiZ9aGdWh/aOOtoyoomTZrIX5jIXzDrw4gKxWiyuD60U+vDWD6jSWZ9aKfWh5ZZH9qp9aG108cj22c6rjj4Xbj2c0W1
M5ocSWGMJosLRDu1QIzlM5pkFoh2aoFomQWinVog2jQQGZ+6szVhyMHWTLF/5zXiIjsauH1sGNIy68mInccMZHE9aafWk7F8ZiCZ9aSdWk9a
Zj1pp9aT1lcdo7TMunL45nDrSsusKwcGKLeutMy60hYZfheZiruDNLWujOUzg8SsK+3UutIy60pbWFfSMcrWIH9///DUfEDP7x8+3ffkne4c
5e1NM1Lvm7F6s7j4/ofuKsKbu8/bx6f7hz43wHCc0tmdcGarCdXnDTi5aMkYi83jYrP4tH24blYKX9MpmT5Tbf/x/rR5aO0NZ2K+b6r0By3o
Ub9zN8j7m88377ftnHY8+7S6v73dNC19bFfHYxsdERqPt29ABzhkuV6X8/C7zcMv7SbVw811W2No6vz2vjuS0v8HqtFO3/5T4/QX7ze/tYdB
7XDA6s8f7m+3i+e7m6fHsYFuDtp05uaJXklAZT+0fy7uf1o8doc/G+1cd8/RiaSgd08G6j7lRnIK6eVzpj9nmpxw6rJN5DPf6PYsaU40X8Xk
3qZtxWYOCepcBpxz5mGTSyjTSnbZDDg6n7yEedpkDuG2ssNuJpz2hWXutO7LB9uXtSaV6LrsGK3qfhySWUeiMzlE+BptGy2dN21D8qcMdZ8K
J22lUMf0hyzTdvLpa/Ka557Oa9519wi3+alfinZZHWWfbv7RLXOyWwz88HR//cti89T6njLc2edbrDudke/Z3DJtE0Ll2uDrtONsvMi0Ewrn
DHV3WDrTUKlS05T2PkWUeHkYXXfHMjPikydbkSGTfcmJFyfSOwPIqf/lg60+dG5chd7JE3p9/7jjDXTICefrdMObbSdzjlxnEwBlH21hqXIn
QPs06dhQQ/qd5JBj99l8e90A5akVyT7W4unt56ZfP2+773YfCc8csuy+kf2IPT0/3N03dTLy+izAjXaKD4mo0euddXmm4f4b2D+1e55156nu
DA/BNPqEp63rzrU3H+VvhsVX5imzMyXY/Hb//JSkTLLdxGh46reb7e37zEPRDOaPf7jIPNBN3e7vf1l83tw+b8tvH16czi/oOfSDcXu7ve6m
a/2UI32sS4X2zcXi15unD4uHxrW/b0y+mczl9Bxkf91ro47M81EWqMwxWhwoNvwxWh0fozXMMdqAlVvAkivgGFbAMaxAx7ACHcMKO8ewAlZ8
AUu1gGNYAcewAh3DCnQMK+wcwwpY1wYsUwOOYQUcwwp0DCvQMaywcwwrYDkVsDoKOIYVcAwr0DGsQMewws4xrICZfsDEPeAYVsAxrEDHsAId
wwo7xwADdtYDNsoDjgEGHAMMdAww0DHAEB8D7GcaNEehmccK5UVb9vXxY00/hvoC9QXqC9QXqC+ovqD6Yqe+RH2J+hL1JepLqi+pvtypr1Bf
ob5CfYX6iuorqq926mvU16ivUV+jvqb6murrnfoG9Q3qG9Q3qG+ovqH6Zqe+RX2L+hb1Lepbqm+pvt2p71Dfob5DfYf6juo7qu926nvU96jv
Ud+jvqf6nur7nfoB9QPqB9QPqB+ofqD6O/jDldYON1Q7ZPFyyOLlKIuXoyxebieLl8NdtQ6XzDpk8XLI4uUoi5ejLF5uJ4uXwx23mHCgXKFs
6xP+KIuX28ni5XChr8P9vA5ZvByyeDnK4uUoi5fbyeLlcN+ow/WhDlm8HLJ4Ocri5SiLl9vJ4uVwf6rDdagOWbwcsng5yuLlKIuX28ni5XB5
lcNdVA5ZvByyeDnK4uUoi5fbyeLlcFefwyV7Dlm8HLJ4Ocri5SiLl9vJ4uVwx5/D5XwOWbwcsng5yuLlKIuX28ni5XCZocPdhA5ZvByyeDnK
4uUoi5ejLF7DMdZmCnbW7l5gOpbdVwl+cA/5zalminYm3mCylogY9qqGz1y7VV4W6LuQdD+t2xX49h8u/vh2fZF8uBhBLTXgDWZ9uc71ttI3
lBfh26B4/zJ+yciQUzK6Q6LmDeaMGRXF3Yr92aBgRrAkzft8PJOwwbxbP99MO0Wz1f59mYpMIKabOfeCmYpM3KGbmBcr2kLFvmWmouP7+EL3
kS9+xwjzDAqW0R+UHcM5VkzI4eBvI1T24/suAf0422NEB4bo4IF1Hxg9BcEP6V9O/viHv//9ahiiN/LrJde+5MepVkw/Pc4R69t/7rfc4FTO
1JC6KzDxzmimnd/tDsV4Z5iKd8by87vdgYl3Bj3MIRllMmYW9DDpZNRnprLItU/0G0DAE+l1RbUzmhzXHIwmi/HOMBXvjOUzmmTincFMaZLx
O8FMadLyJPtgh9Rx5/hruKw7MJHOaN3F6LAY6QxTkc5YPqNDJtIZ7JQOuTmCndKhKyWSC/GF5+0fatAhE2SM1p6MDotBxjAVZIzlMzpkgozB
TemQCTIGN6VDP3FYIfiKePHgq8zOmHM9Pa8Ruzu7ixHBiV1lxH4VzTf73jBDWwxNhqnQZCyfGVomNBn81ND6iSk0O7Qhm0qu/WcEYLDBcYYw
C/Y58goc90UYBRbJrmGK7BrLZxTIkF1DmFIgQ3YNoaxAt1zufu2G4FGvye6/I96ErZ4zBJOw45OdPUc7RFlNphVjTXbVS5rckZ/VZNrAN9Ge
VUGT+Yrn0WYXq0lRosbjP+8yEQYew2BaYVR71qcUxJxHG4KBVooMBTYV81W0Fceq5yJTcXfgxNTARfKZgRPMwImpgRPMwImpgZNTtPnuEb0c
jAB3US1p1zGvynGXklGlLKpSTqkyks+oUjKqlFOqlIwq5ZQqSym5uv8qByWqcbbimOzL8U4to0NV1KGa0mEkn9GhYnSopnSoGB2qKR3WJOVy
SWbi0xdjqzgHorOMqHFsFecyNDNG4244M0a6OEZ6aowi+cwYaWaM9NQYaWaM9NQYRWvEkU5AQ9Om2hq/mO1fywHohlHiGBJglGiKSjRTSozk
M0o0jBLNlBINo0QzpcT4uOTtbQ7klgG5LmnrnKkYD6zhQG6Z8RlDLsz42OL42KnxieQz42OZ8bFT42OZ8bFT4xMtPWNWCw2Oi3ZBur96kgsi
SXk1jpEnRo2uqEY3pcZIPqNGx6jRTanRMWp0U2r0E4miuifA9kE47QxEHkTV8roco3CMLn1Rl35Kl5F8Rpee0aWf0iWzFbz0U7oMkwz67hkz
ztWav3qqEiKMeV2OEUlGl6GoyzCly0g+o8vA6DJM6ZIJ0CynVn5xbuWLiGztREW+rdFefLFn5zXiYivyw9vndz8ck4E5Dgrnh7CYgdlNZWDe
kZ8fQiYD81CTHUKx5CMj5SHM37Ta/bsebaD7M1AKZsekYI7D4owGi2u/qRTMO/IZDTJrv/KbrZmK5zsRfkaD2dtWu38GyRCByjNQCRHnzytw
5AUwCiyu+KaSMO/IZxTIrPiGmqwCZSFEW1RgcuPqx83Dzzd3pMj8javjiDLHHx2TpnkcUeb4I19xJF0wg1NcSk7ld96RzwwOs5QcarKDwywl
B/4IOzjpjavEXaXxaYOCPeEVTJIzOa5WmNzKMQGF0WVxyTeVW3lHPqNLZsk31GR1ySz5Bi4Nq0uT02V8vbAThgG7KqnrnKkYD7DmwM5VHBk+
zAAVl5NTuZt35DMDxCwnh5rsADHLyYGsxA4Qe7dr95+GBXn7h1OEcGa9F1GcGAUW13tTCZZ35DMKZNZ7Q01Wgcx6b2BrsQp0xStBnXAMvE1J
V+dMxXhILQdvruJIIGNGp7iMnMravCOfGR1mGTnUZEeHWUYOXDh2dOKbdzb/RGPyciX1tzvUupabxoxJruL5VMVVpuJXEQmvfyNmTIrL0akc
0DvymTFhlqNDTXZMOGaSnxqTsBs82zWXwJiLKynqnKkYQ8RzQxMKXLb+jZihKa5up9JK78hnhoZZ3Q412aHh6IeBHxo6s9qxSdujD9f3i658
uL+7uX7sDq3e3L1/fnx6+G3x4/bu+kMzZf2FTqk66Yg39UYrUTic6aR/cf/mG6l9KNYIO1SYN0JqXXpeLYn2cfN+JwFl9mHxIoZ78kZpW+xB
lyiui5u/MbL8pOqPfaCjQgdVfLw7LvV5+/D+YfNTMzbBlaWbPvb28NymQW2PBktTfL79ln13//D086Y9RDKl9i6XXL9A7lReVqOnteAbsYxO
02WfDS/v4n9jgyzV0Mt4etIOUPFp0Xv79sUnBqjPAfdPTw+b+4dm8DcNtn/eNOuwN47vQWN5/e3pCDP9z/+x+B0Mo+n810bsHFNbpU8jt+HX
fjeD50X2yTaj4dchEdkO/f/1fHP9SyxQJPJePtatx4J+eeauTwXXbWftdmf5daPq/uT00PTus8iS+bUK8XMXuee6xpWPn2vbdjvHkelg1gu1
iq+VTZTA10T226+9S1RSrNQmxPx66RP9dD7rD29fKmepZaKe6FHSTWMQiXZ2H+vXyUtnXyqnO7f2h4uk4SDFy4ajR4eGpTMvG959rG9YDg/h
tCT8+S7tKz3X1jvzHd5G7qEQJ6Xc/viUe6hz2thRzf3nPqn0z8/tfQIvDyDuPCjhzzft9eWw5sxjavo0aO+Pe/NhHzEjyvHMi3OKvdtNEZcT
5npQZGT0cNk5BdkfFfxj3+jJiI72EKBIMnB2CTY/Pw7fcPqnf/2//5/FWEEtbreft7d0aNAh6wQcE0pyaeSwLlGuUV51JY6NdC4IlXFiBokr
h/+0pp9UBYu1Pg3lOf1Y0Y8L+nFJP9b046qrTXIwZ0RaB4fElQ6JK/vyEuUa5VVXkgRMgvuElOf0Y0U/LujHJf1Y04+rrjbJwYytT0x5Tj9W
9OOCflzSjzX9uOpqD2doWsM8a2dYMNLpIIFE7yXm5RKTQLXkYg/Nk2fd5AAWzlCn1qPsLo8apkaMzI5b2Mzb4BCm31thG0cBespw76uWSDzT
u5FkNk9J2HoV9O2jJrfQa3PsddNA+J7sCqE1V+bdoWsFXWvEJLqUaUyL8uSsnazAh6WBeHKC/ayFEaLaLfeg3sDF5c6h9INGWshK0Sdn7dQT
LpA9YxVD692EyJbub97AY2ZfSy2HQWJk2AiWitmvUW5AOSPF9UAEXBzzMmLqZdpwczfRhXsuilEcMbFNF9jOfQGSFnMElB4N/WifNdNRuOOX
LCesm7v0X+3cE156Jycjvne51W9fr5mJwpuftZNNePQU9Bc7X4T84rNY8ZyreJWp2K+n/32h3bc/Nl/S7u9x7c0923yku3v3hns7t7f3v+bN
sf9sDZruZgDwGC+SaNEsIava9sBLMyfHp+6sm3jjY5fXkBm+k8xLWSb4rLuDlYQdm76iYV6xP5AZ8E3t/vD4rjLvOHybueEvVTznKl5lKu4O
f65dbvhzz84cfpc5hDNO3d7RvOKsX5hgdpGo3TJqbx7t1iaYhZx1aw5MRfLaG6cyjNpLFc+5ileZirtqz7XLqT337Ey1R9u17TwYem4P6PZr
rX4OliraMYrua7bLLyy6zrDM6mdsjM6GWR+n7FLFc67iVabirrJz7XLKzj07U9kxLahZWkDZodNRoI9PSJXtGWX3NdslJxaa3Z+Y1DIaGybG
nKpLFc+5ileZiruqzrXLqTr3bLWqaV+1uzHo9tOHzeJP29tte33P893N9XghYLf4+unmrpGKLdUurUDHk6WldXfFaWE3y6SrceEnqgQsl3+9
f3j6cPImlB/vbi/v3inmnb6RiqlF2wmmbjsh6sCO/MyTgSF6Z57tr1xn1/rNU1hbtQke+mtk+1fOzvqRUMBxWRnaB846taNHZSncPLW9iD+Q
kHxS6UEId9m76+7YV72Q7IX0NDTr/JsQeFtlX7X3713fbjd3j9uHDrKfnh+uP2we2xuwnhrVdnlpgd0+x/m2wfPN0/b2t8WPz/22Fe1G/fD8
8Hn72849lM6Gbtv+/sfNj2MNZQs13DJqZXF933yoHx67/eTl17TN+Pb6qbHUVty2u1lzrCzG5l5WVmqydru18n/c37SI2m6uP7S16FXf/tre
Mdld87S5vt4+Po52sKOXttH+Yuiu2egWKOA2vHjD0sOdLi6fb2+pzWQPqevw2/f/5fmxvYgal0QlD7X9+uH25n3T4Ob2us3FM7b3wlxs/znt
l3WWCY3intT2/RiMdt+JdhLVdzkvBe7eCUaKa/NKNIMOVWSXzxbLf8vZXCP9rBt8qCt9FVJ0jwBGimyl9P1xMhUSX0rQSWsvJWBFwgS7S8ne
bh/uH+9vFx8GU4QlNti43n56Wjx14ZHeBP1yxwR3zI+/ONb5yCx2LbBUqUXNdzc/f3jasZ5SDdV9d35u4NV8c5tKw0b6t/eN3dzhvyx+frh/
/vQ41NK8wYeKRg1v8rqiuqVevqgrKuq6qL+71Ssqd5OH1qvcdZY9uppSpdBdF7i5ue0/jr/FXjFbj5xUhxz42+sP22btm7qbDia1jqyDR60j
65AxaLn4pH6h0+LDhvzjp/vua9VOtF56v26Ee/f98qkdWd3MbPN8d/1h8dP9w/Z68/iUEdbt2eOev8fOpeYeHv2pX0b+1NcQwD18kcfGoAfx
1HMpAdsnR2/rRd7bDmI56p2XkaP0kpFCL8WdN2ovA+oMH8Oel0Jd4rZq25uBWusHIvJCsJfsuTmb7/Zn+u2Z5MagRPOEf4I2obZ/A07z3fYK
atv8t8VjB8hz247t3UL9dC65ZYhEYJ/Fcx8578fPU3K7EL5M+E69/Fi1rzd8rLp3HFqSKdVl+K/th5k+Y6K/l/Jx8fH+/fYWrJK7+8/9Qqi7
Bv3jzRMmHf2HrLupAteFd+sK3Gs9LDl+d3vbhrR6N/DYTFuGWVp3tPuHp81DRzvdvL//1Li9+GLz7x9u7h/66d3wkelO///Q+MRN8x8Xd88f
f2yDdQOzQvzrv/y/enHdusfHRVPZLH5sln7dplBb3S+x2mjeRSw+tU53+qvr++PWqPSPfTB4KSrqyaGe7BurqaSiSv9YW0kPlVTfUtX7mahW
15Ss0YYdamm0VdWYi6r9Y63mu42UbgSpW90NT+P/1bQcRiFdw0qYmi9t6MkIA/4/ZT42HYZ/R0bRik8f6QlSN+3nqiVX/zh88V8+2qPz8ubh
8amZY/0amcTLYHQPye+3m18mH5T0YNPBm/v3uUdU1+pd+3rNHObpIbeqaFTyPQSQKYw4HWE0jnH7Ed5ufiL7a+cCv8KWF4/tJkuzzmlNGT93
mkaA2+NIhe/vqjynHyv6cUE/LunHGpWu+n/oI7weZ0V8f2flOf1Y0Y8L+nFJP9aodNX/A8lRkKNIjiI5iuQokqNIjoIcNcrRkKNJjiY5muRo
kqNJjoYcPcoxkGNIjiE5huQYkmNIjoEcM8qxkGNJjiU5luRYkmNJjoUcO8pxkONIjiM5juQ4kuNIjoMcN8rxkONJjic5nuR4kuNJjoccP8oJ
kBNITiA5geQEkhNIToCcMMiR/XG3poSc/seKflzQj0v6sUalq/4fSA7wLAnPkvAsCc+S8CwJzxJ4liOeJfAsCc+S8CwJz5LwLAnPEniWI54l
8CwJz5LwLAnPkvAsCc8SeJYjniXwLAnPkvAsCc+S8CwJzxJ4liOeJfAsCc+S8CwJz5LwLAnPEniWI54l8CwJz5LwLAnPkvAsCc8SeJYjniXw
LAnPkvAsCc+S8CwJzxJ4liOeJfAsCc+S8CwJz5LwLAnPEniWI54l8CwJz5LwLAnPkvAsCc8SeJYjnhXwrAjPivCsCM+K8KwIzwp4ViOeFfCs
CM+K8KwIz4rwrAjPCnhWI54V8KwIz4rwrAjPivCsCM8KeFYjnhXwrAjPivCsCM+K8KwIzwp4ViOeFfCsCM+K8KwIz4rwrAjPCnhWI54V8KwI
z4rwrAjPivCsCM8KeFYjnhXwrAjPivCsCM+K8KwIzwp4ViOeFfCsCM+K8KwIz4rwrAjPCnhWI54V8KwIz4rwrAjPivCsCM8KeFYjnhXwrAjP
ivCsCM+K8KwIzwp4ViOeNfCsCc+a8KwJz5rwrAnPGnjWI5418KwJz5rwrAnPmvCsCc8aeNYjnjXwrAnPmvCsCc+a8KwJzxp41iOeNfCsCc+a
8KwJz5rwrAnPGnjWI55BuWhKkkN41oRnTXjWhGewBbt/IDnAsyY8a8KzJjxrwrMmPGvgWY94BgfAE4fQE4fQE4fQE4fQE4ewr3TV/8PIuAsO
l272C+/0qsffry7+48utGSwDaWVHKzVafNF6ilZItOahRQzWJf3S4h3R2P62W36/wSL13RuRv822X/hinyC9vvA1XvfFmzIv2d458QYLmOyO
fXA7dxXTaqjvIIRwF0m2XTprl4BY9mR3S0KIYnJ0JSZzVWOvnTMszbFE2pX63dv/+HKnyOO+7n6STpNsmiTTJJcmqTTJpEkiTfJokkaTLJok
0SSHJik0yaBJAn3k6SNNH1n6SNJHjj5S9JGhjwQ5eXLS5GTJSZKTIydFToacBBk5GWlvZJx25bBD5pPL1L57+6fzqxNS+78peVrJueNn78io
R0Xv7rv27u8kX033bBpyBGfdbg68wVm/SQOf0Bte7xfOsnsqcBZn/V4JluKtz/q2/5Ujdw7Gz2zj7llxtW/Fi30rXu5bcZ1UbJSb47+k8l/6
fUOqJs2RIqhf9Jrdd2b86GSoRF70mQG+7X9lLh/r5GFD+fRk+OLQBr1fDtswvXP46qRvlP6JGW6ZvbAs15iMG1PDYzuNnfONrZjGVtnGdNyY
GR7baWzFN3bBNHaRbczGjbnhsZ3GLvjGLpnGLrON+bixMEIkbuySb2ydaexv6Qt8FW2Iiejrnoe3rIO3pN042oyjvTjaiquCt+oSe3zb/8rC
W9bBW6bwljy8FQNvWQdvmcJb8vBWDLxlHbxlCm/Jw1sx8JZ18JYpvCUPb8XAW9bBW6bwljy8VQneaoD5FLxVHbxpqBXtEdMWMe0QV8G7zWqB
3WIG3qoO3iqFt+LhrRl4qzp4qxTeioe3ZuCt6uCtUngrHt6agbeqg7dK4a14eGsG3qoO3iqFt+LhrUvw1gPMp+Ct6+CtKXZBoQuKXFDgogre
zUxVI4jBwFvXwVun8NY8vA0Db10Hb53CW/PwNgy8dR28dQpvzcPbMPDWdfDWKbw1D2/DwFvXwVun8NY8vE0J3maA+RS8TR28DYXUKKJGATWK
p1XB23a7KN/2v7LwNnXwNim8DQ9vy8Db1MHbpPA2PLwtA29TB2+Twtvw8LYMvE0dvE0Kb8PD2zLwNnXwNim8DQ9vW4K3HWA+BW9bB29LkV4K
9FKcl8K8VfB2J2cWIV8G3rYO3jaFt+Xh7Rh42zp42xTeloe3Y+Bt6+BtU3hbHt6Ogbetg7dN4W15eDsG3rYO3jaFt+Xh7UrwdgPMp+Dt6uDt
iIBA/AOiHxD7oAre/uTMgYnAwNvVwdul8HY8vD0Db1cHb5fC2/Hw9gy8XR28XQpvx8PbM/B2dfB2KbwdD2/PwNvVwdul8HY8vH0J3n6A+RS8
fR28PfFiiBZDrBgixVTBO5yceRBkGHj7Onj7FN6eh3dg4O3r4O1TeHse3oGBt6+Dt0/h7Xl4Bwbevg7ePoW35+EdGHj7Onj7FN6eh3cowTsM
MJ+Cd6iDdyC6FrG1iKxFXK0aeMvlyVkAb4uBd6iDd0jhHVh4Zxs7zzaWhXdI4R1YeGcbW2Uby8I7pPAOLLyzjV1kG8vCO6TwDiy8s41dZhvL
wjuk8A4svOWyAG8i8okwBe9ETB7eckksQiIREoeQKIRV8BYt8wF8wjy+5bIK33KZ4Lv7JwbfIo/vTGM5fL9s7JxvbMU0tso2lsP3y8ZWfGMX
TGMX2cZy+H7Z2AXf2CXT2GW2sRy+XzZ2yTe2zjS2g28x4HwK33VhSymI3UrkVuK2ErW1Ct9t2FKA58rguy5uKdO4peTjlpKJW8q6uKVM45aS
j1tKJm4p6+KWMo1bSj5uKZm4payLW8o0bin5uKVk4payLm4p07il5OOWshS3HIjPk3FLWRe3lJJY10S6Js41Ua6r8N1eBybBv2bwXRe4lGng
UvKBS8kELmVd4FKmgUvJBy4lE7iUdYFLmQYuJR+4lEzgUtYFLmUauJR84FIygUtZF7iUaeBS8oFLWQpcDoT8ycClrAtcShpqRYcB6CwAHQWo
wnd7X5nCuQAG33WRS5lGLiUfuZRM5FLWRS5lGrmUfORSMpFLWRe5lGnkUvKRS8lELmVd5FKmkUvJRy4lE7mUdZFLmUYuJR+5lKXI5XBQZDJy
Kesil1LTKRU6pEJnVOiIShW+2xvkNM6rMPiuC13KNHQp+dClZEKXsi50KdPQpeRDl5IJXcq60KVMQ5eSD11KJnQp60KXMg1dSj50KZnQpawL
Xco0dCn50KUshS6HA0yToUtZF7qUhk5P0eEpOjtFR6eq8G3bi1txjorBd13sUqaxS8nHLiUTu5R1sUuZxi4lH7uUTOxS1sUuZRq7lHzsUjKx
S1kXu5Rp7FLysUvJxC5lXexSprFLyccuZSl2ORysm4xdyrrYpbR0qo8O9dGZPjrSV4Xv9uSIxfk+Bt91wUuZBi8lH7yUTPBS1gUvZRq8lHzw
UjLBS1kXvJRp8FLywUvJBC9lXfBSpsFLyQcvJRO8lHXBS5kGLyUfvJSl4OVw4HMyeCnrgpe4ubkvVygvUPZdr8F3e9Odw7lTBt910UuZRi8l
H72UTPRS1kUvZRq9lHz0UjLRS1kXvZRp9FLy0UvJRC9lXfRSptFLyUcvJRO9lHXRS5lGLyUfvZSl6OVwEHkyeinrope47L4vVygvUPZdr8F3
e2m9x3loBt914UuZhi8lH76UTPhS1oUvZRq+lHz4UjLhS1kXvpRp+FLy4UvJhC9lXfhSpuFLyYcvJRO+lHXhS5mGLyUfvpSl8OVwQH4yfCnr
wpdI4tCXK5QXKPuuV+C7S5wQcE6fwXdd/FKm8UvJxy8VE7+UdfFLmcYvJR+/VEz8UtbFL2Uav5R8/FIx8UtZF7+UafxS8vFLxcQvZV38Uqbx
S8nHL1UpfkkXN8jJ+KWqi1+qJd0aQZdG0J0RdGVEFb7FyZlc4v6IPL5VXfxSpfFLxccvFRO/VHXxS5XGLxUfv1RM/FLVxS9VGr9UfPxSMfFL
VRe/VGn8UvHxS8XEL1Vd/FKl8UvFxy9VKX45XCgyGb9UdfFLZHLpyxXKC5R912vwLRt8C9xrwuC7Ln6p0vil4uOXiolfqrr4pUrjl4qPXyom
fqnq4pcqjV8qPn6pmPilqotfqjR+qfj4pWLil6oufqnS+KXi45eqFL8cLrqZjF+quvilknTLDl2yQ3fs0BU7Vfhuz11K3LfD4LsufqnS+KXi
45eKiV+quvilSuOXio9fKiZ+qerilyqNXyo+fqmY+KWqi1+qNH6p+PilYuKXqi5+qdL4peLjl6oUvxwuYJqMX6q6+KWioVZ0+RPd/URXP1Xh
W7fX8+MeKAbfdfFLlcYvFR+/VEz8UtXFL1Uav1R8/FIx8UtVF79UafxS8fFLxcQvVV38UqXxS8XHLxUTv1R18UuVxi8VH79UpfjlcDHYZPxS
1cUvkXSvL1coL1D2Xa/Bd5v1TeN+MgbfdfFLlcYvFR+/VEz8UtXFL1Uav1R8/FIx8UtVF79UafxS8fFLxcQvVV38UqXxS8XHLxUTv1R18UuV
xi8VH79UpfjlcGHdZPxS1cUvlaHb8uiyPLorj67Kq8K37bMaftv/zOK7Ln6p0vil4uOXiolfqrr4pUrjl4qPXyomfqnq4pcqjV8qPn6pmPil
qotfqjR+qfj4pWLil6oufqnS+KXi45eqFL8cLlKcjF+quvilsnSLI13iSHc40hWOVfh2Db4t7nNk8F0Xv1Rp/FLx8UvFxC9VXfxSpfFLxccv
FRO/VHXxS5XGLxUfv1RM/FLVxS9VGr9UfPxSMfFLVRe/VGn8UvHxS1WKXw4XfE7GL1Vd/BJpXvtyhfICZd/1Gny3iY4d7hll8F0Xv1Rp/FLx
8UvFxC9VXfxSpfFLxccvFRO/VHXxS5XGLxUfv1RM/FLVxS9VGr9UfPxSMfFLVRe/VGn8UvHxS1WKXw4Xz07GL1Vd/BIJpPtyhfICZd/1GnyH
Bt8e998y+K6LX6o0fqn4+KVi4peqLn6p0vil4uOXiolfqrr4pUrjl4qPXyomfqnq4pcqjV8qPn6pmPilqotfqjR+qfj4pSrFL4cLkSfjl6ou
fonE6H25QnmBsu96Bb7bjNky4F5mBt918UuVxi8VH7/UTPxS1cUvVRq/VHz8UjPxS1UXv1Rp/FLx8UvNxC9VXfxSpfFLxccvNRO/VHXxS5XG
LxUfv9Sl+CVd1K0m45e6Ln6pl3RLOF0STneE0xXhVfgWJ2dqifvC8/jWdfFLncYvNR+/1Ez8UtfFL3Uav9R8/FIz8UtdF7/UafxS8/FLzcQv
dV38UqfxS83HLzUTv9R18Uudxi81H7/UpfjlcIH8ZPxS18UvtaDb6+nyerq7nq6ur8K3bPAtcI89g++6+KVO45eaj19qJn6p6+KXOo1faj5+
qZn4pa6LX+o0fqn5+KVm4pe6Ln6p0/il5uOXmolf6rr4pU7jl5qPX+pS/HJIbDAZv9R18UstKasCJVWgnAqUUqEK36rBt0R+BQbfdfFLncYv
NR+/1Ez8UtfFL3Uav9R8/FIz8UtdF7/UafxS8/FLzcQvdV38UqfxS83HLzUTv9R18Uudxi81H7/UpfjlkHBjMn6p6+KXmoZaUbIPyvVBqT6q
8N1eHKuQ94PBd138UqfxS83HLzUTv9R18Uudxi81H7/UTPxS18UvdRq/1Hz8UjPxS10Xv9Rp/FLz8UvNxC91XfxSp/FLzccvdSl+OSSCmYxf
6rr4pdaUhYaS0FAOGkpBU4Vv0+BbIx8Ng++6+KVO45eaj19qJn6p6+KXOo1faj5+qZn4pa6LX+o0fqn5+KVm4pe6Ln6p0/il5uOXmolf6rr4
pU7jl5qPX+pS/HJIUDQZv9R18UttKDsSJUei3EiUGqkK37bBNwQy8UtdF7/UafxS8/FLzcQvdV38UqfxS83HLzUTv9R18Uudxi81H7/UTPxS
18UvdRq/1Hz8UjPxS10Xv9Rp/FLz8Utdil8OibMm45e6Ln6pLWXtoqRdlLOLUnZN4JvyTbfz9bdf/emrt1/9sUs2/en+4anLQn++Wny63fzW
Zv19uP+prdplm/am/UL84de7LtetQLoayv2MLNSPN/9MKaa9MZQy/m772KaW/lpP5ws2bTf+9NBll19+LVHhDz8tNl3u+fu+eXq4Bcfbz5ub
2yGt7/JrV9FIl39++2m7eXrZyvXT8+Z28fRwEzfTwuLv2/zaraTFQ1exTasrqPd//nDfKK5LwT00Ypdd3t0+M3ejypvrbac2qrO6v73dNC/4
8f45ejUr0Nbi+v6xeTvDPo9Myf2wvI21gxpxcuNuLL6/f2q0cDP2L/dgq/+3O1rIPeUGBVKK8NxTftDb4/1tLvvxoNnFx83Dzzd3mUc6Nb69
u3vuEzh3eIweap7qk9G1ejgbUAnF5FLe9wrr8Zl3wmZMed/9zqRHG4VYTkiX+Em+gVLzQvCtMlzWJtPli3JvoPO8EDgE4zkhPnoTzwhB1NgE
Tkjo8hj1Y7Yros8R1w9Uj+C8CLvsBugNRjX/Hsjuxb5HI/3MLMmHdWuzf3y++fSxAfbi9uanbefK/he7fNOgYLG5e9/8fwedxmg3Ny1Me19m
w5Dsu7czGzuz7zc3TcWnxdPNx+3in7cP92Sdrtu0/na1eGgcQOzRftjcft78vF28317f3twNLtC11vzd2z/22ago8TnQ/OH54X3jNTpR7fON
E3emy8r98LlxFovftpuHx4VY/M//sfhj9/aLpw83j90/N+LoXYeqNqkq81VN1NOhtktqq3xtscxV90l1zVTPth6S6oap7jPV/TKpbvPVZe7l
vUiqO6Z67uW9TKr7fHWVbV0l1QNTPdu6ThGzzNfXu83T96Mzhe9u7m4+Pn8ka+ltIvHFHfwvru/v7j/eXHfmlntIdN+Gx02D7caG7j89tZJz
3wfXbSVuPt08NU1evD3PPqP6L03bl+SRtgt/2e39yWCL/a/t4vt/eNnKSaqbk/Pnj8+3m6ebz1u4isX3f37R8smf7klEp7u3sNdvUZ6jXKEk
e75EuUZ51ZXIxuqQjdXBiztM6xymdQ7TOoc0iA7zSWcHCcgr7ODCHYg/DjNnB+KPQwJFB8aRc4MEZBR2oFY4UCscqBUO1AoH5+zA6XB+kIBc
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
NF7Wc3VFzg0nFFTNCYWKFiqcG04oqJoTCko1zq0/oaDKDGI1cUJBHXBCQdWdUJj3hvs5t1c5oaDmMs7V7BMK83RFzg2IUjUnFGpaKDm3A04o
qLoTCvPecD/n9ionFL40XtZzdUXODScUVM0JhYoWKpwbTiiomhMKSjfOrT+hoMoMYjVxQkEdcEJB1Z1QmPeG+zm3VzmhoOYyztXsEwrzdEXO
DTx0VXNCoaaFknM74ISCqjuhMO8N93Nur3JC4UvjZT1XV+TccEJB1ZxQqGihwrnhhIKqOaGgzMmZ6k8oqDKDWE2cUFAHnFBQdScU5r3hfs7t
VU4oqLmMczX7hMI8XZFzAw9d1ZxQqGmh5NwOOKGg6k4ozHvD/Zzbq5xQ+NJ4Wc/VFTk3nFBQNScUKlqocG44oTDV4n/rMRfax//04WG7Xdw8
bT8+Lv71X/774uHm8ebu58Uf/ua7xebu/WJ7fX93//HmenF789O2eYe/tM3qtvnv3v6xedHl10v/5unhedu85t3d8+Z28eH54f3tdvGwedp2
b9E+3zrd1ber/h+bOhJVvn+4ud4u3m+vb2/utovt5vrD4rft5mGo177g75pXW4jFp/bRZsCWzf+9+Wlz+9hUX93f3m4eFpuP9893T18PtVoq
8+/uHp82zX99urm/W4iTN3K6WksSbLv9083D41P3Hm1FNVmvc45932/urh+2m8dtXcVAvZPUOzndO7N82TtZ0zsj0t71FSfqyUzvqioq6p2i
3qmK3umXvVN9vYlqJu2dqlKLzXSvrqbr3vT69vl9Yz79Gzfl4tvG2QxVl33XF/d3t7+9aUCM57bvO6P8S2urWo0Y/3hzd/Px+ePi4u35CUS0
dtK2uIYV4ckXZpk+a0ZsTUi145OTUt04phNS/fgkL7XVwV9O3v7cKrAbtMem1g+b285+qKtdA/2/yvFVo3+NgNb/69tv1oufNtdP950j+Uvr
P03ov+EGvJauXKG8QHmJco3yqivbHjUS7LKXYBE87soVyguUlyjXKK+6kiQISECEpitXKC9QXqJco7zqSpIgIQFfuK5cobxAeYlyjfKqK0mC
ggR8QLpyhfIC5SXKNcqrriQJGhIwoe/KFcoLlJco1yivupIkGEjAV7MrVygvUF6iXKO86kqSYCEBh2e6coXyAuUlyjXKq64kCQ4SwFDvyhXK
C5SXKNcor7qSJHhIAA20K1coL1BeolyjvOpKkgBMWmDSApMWmLTApAUmLTBpB0w6YNIBkw6YdMCkAyYdMOmASTdg0gGTDph0wKQDJh0w6YBJ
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
uWKtXB3fyhVr5Qf2O2PlqmzlirVytbeVq9jKVb2VK9bKVdnK1bSVqyor1ydnlijyR7dyzVq5njHqusrKddnKNWvl+vhWrlkrP7TfqZXrspVr
1sr18a1cs1Z+YL8zVq7LVq5ZK9d7W7mOrVzXW7lmrVyXrVxPW7musnJzcuboGMvRrdywVm5mjLqpsnJTtnLDWrk5vpUb1soP7Xdq5aZs5Ya1
cnN8KzeslR/Y74yVm7KVG9bKzd5WbmIrN/VWblgrN2UrN9NWbqqs3J6ceTpqdnQrt6yV2xmjbqus3Jat3LJWbo9v5Za18kP7nVq5LVu5Za3c
Ht/KLWvlB/Y7Y+W2bOWWtXK7t5Xb2MptvZVb1spt2crttJXbKit3J2eBjoMe3coda+Vuxqi7Kit3ZSt3rJW741u5Y6380H6nVu7KVu5YK3fH
t3LHWvmB/c5YuStbuWOt3O1t5S62cldv5Y61cle2cjdt5a7Kyn1LGaYz20c3c5YwljRWGnZfZea+bOaeNXN/fDP3rJkf2u/UzH3ZzD1r5v74
Zu5ZMz+w3xkz92Uz96yZ+73N3Mdm7uvN3LNm7stm7qfN3FeZeUt+E3SxwtHNnGW/2RlsKFvFfrNl9ptl2W/2+Ow3y7LfDu53auZl9ptl2W/2
+Ow3y7LfDu13xszL7DfLst/s3uw3G7PfbD37zbLsN1tmv9lp9putYr+5ZWPmkm4/ObaZO5b+5mbQoVwV/c2V6W+Opb+549PfHEt/O7jfiZm7
Mv3NsfQ3d3z6m2Ppb4f2OzVzV6a/OZb+5vamv7mY/ubq6W+Opb+5Mv3NTdPfXBX9zYnGzBVdUXR0M2f5b24GH8pV8d9cmf/mWP6bOz7/zbH8
t4P7nZp5mf/mWP6bOz7/zbH8t0P7nTHzMv/Nsfw3tzf/zcX8N1fPf3Ms/82V+W9umv/mqvhvTjZmrukesaObOUuAczMIUa6KAOfKBDjHEuDc
8QlwjiXAHdzv1MzLBDjHEuDc8QlwjiXAHdrvjJmXCXCOJcC5vQlwLibAuXoCnGMJcK5MgHPTBDhXRYBzqjFzQ5f9Hd3MWQacm8GIclUMOFdm
wDmWAeeOz4BzLAPu4H6nZl5mwDmWAeeOz4BzLAPu0H5nzLzMgHMsA87tzYBzMQPO1TPgHMuAc2UGnJtmwLkqBpzTjZlbupHz6GbOUuDcDEqU
q6LAuTIFzrEUOHd8CpxjKXAH9zs18zIFzrEUOHd8CpxjKXCH9jtj5mUKnGMpcG5vCpyLKXCungLnWAqcK1Pg3DQFzlVR4Fx7B4+ja3OPbuYs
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
LLhwfBZcYFlwh/Y7Y+ZlFlxgWXBhbxZciFlwoZ4FF1gWXCiz4MI0Cy5UseCCPznTPQsuHJ8FF1gWXJjBigpVLLhQZsEFlgUXjs+CCywL7uB+
p2ZeZsEFlgUXjs+CCywL7tB+Z8y8zIILLAsu7M2CCzELLtSz4ALLggtlFlyYZsGFKhZcCI2Z9yy4cHwWXGBZcGEGKypUseBCmQUXWBZcOD4L
LrAsuIP7nZp5mQUXWBZcOD4LLrAsuEP7nTHzMgsusCy4sDcLLsQsuFDPggssCy6UWXBhmgUXKlhwcrlcNmbesuD6n0c1805k1swzjbHD3j07
aeZ9W6yZs6+ymur3HmbONnZxhH6/MPOo3zkzZ1/lcqLf+5g529j68H6/NPO43xkzZ1/lKvMqlWYevRj9UWXmVC81c/ovjJmjEyUzT2UzZi4a
M1e9nYjjm7lgzVzMGHZRZeaibOaCNXNxfDMXrJkf2u/UzEXZzAVr5uL4Zi5YMz+w3xkzF2UzF6yZi73NXMRmLurNXLBmLspmLqbNXFSZuWzM
XPd2Io9v5pI1czlj2GWVmcuymUvWzOXxzVyyZn5ov1Mzl2Uzl6yZy+ObuWTN/MB+Z8xcls1csmYu9zZzGZu5rDdzyZq5LJu5nDZzWWXmqjFz
09uJOr6ZK9bM1YxhV1VmrspmrlgzV8c3c8Wa+aH9Ts1clc1csWaujm/mijXzA/udMXNVNnPFmrna28xVbOaq3swVa+aqbOZq2sxVlZnrxsxt
byf6+GauWTPXM4ZdV5m5Lpu5Zs1cH9/MNWvmh/Y7NXNdNnPNmrk+vplr1swP7HfGzHXZzDVr5npvM9exmet6M9esmeuymetpM9dVZm4aM3e9
nZjjm7lhzdzMGHZTZeambOaGNXNzfDM3rJkf2u/UzE3ZzA1r5ub4Zm5YMz+w3xkzN2UzN6yZm73N3MRmburN3LBmbspmbqbN3FSZuW3M3Pd2
Yo9v5pY1cztj2G2VmduymVvWzO3xzdyyZn5ov1Mzt2Uzt6yZ2+ObuWXN/MB+Z8zcls3csmZu9zZzG5u5rTdzy5q5LZu5nTZzW2XmrjHz0NuJ
O76ZO9bM3Yxhd1Vm7spm7lgzd8c3c8ea+aH9Ts3clc3csWbujm/mjjXzA/udMXNXNnPHmrnb28xdbOau3swda+aubOZu2sxdlZn7kzOz7O3E
H9/MPWvmfsaw+yoz92Uz96yZ++ObuWfN/NB+p2buy2buWTP3xzdzz5r5gf3OmLkvm7lnzdzvbeY+NnNfb+aeNXNfNnM/bea+ysxDY+ait5Nw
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
/T+aTACO
"""
_WHEN=dict(zip(TOPICS+CALCS,"""you have a company’s financial totals and need measures such as its current ratio or profit margin.
a diagram shows several payments and receipts and you need every interest rate that makes their combined value zero.
two machines wear out in different years and you must compare replacement costs or solve for a resale price.
you need to rank projects both by what they are worth today and by how quickly they repay the initial cost.
repairs or replacements happen every few years forever and you want the cost in today’s dollars.
you know a project’s value today after expenses and must work backwards to find its yearly revenue and return.
the question says ERR or external rate of return and gives amounts for each year and a rate for reinvesting receipts.
you want to know whether the extra benefit from choosing B justifies paying more than for A.
you see a triangle of percentages comparing each project with less expensive ones.
you know the first cost, an equal yearly amount and the final resale value and need the project’s rate of return.
you have tried two interest rates and need to estimate the rate that makes the project break even between them.
you need to know how long it takes to get your money back, with or without interest.
yearly savings or running costs change by a percentage and you need their combined value.
a company uses both loans and owners’ money and asks for its average funding cost, also called WACC.
one amount is missing from a list of what a company owns, owes and has left for the owners.
you start with sales and expenses and need profit before or after tax.
you want to compare an account with last year or express it as a share of a total.
you need the cheapest age to replace equipment or must decide whether to keep the old machine.
you want the least expensive time between planned repairs given the risk of a breakdown.
a survey asks how likely people are to buy and you need to predict the share who actually buy.
a product spreads through advertising and word of mouth and you have innovation and imitation rates.
you see awareness, trial, availability and repeat buying percentages and need sales or profit.
two diagrams show different projects and you need the interest rate at which both have the same value.
the question names one way an asset loses value and asks for its value or loss in a particular year.
you know the loan term and annual interest rate and need the payment or the amount still owed.
different machines wear out after different numbers of years and you need a fair comparison period.
you need the selling price that would make two machines equally expensive to own.
you must select projects using a table of returns and a minimum acceptable rate.
the question gives ratios instead of some account balances and asks you to fill in the missing dollar amounts.
you see symbols such as P/A or F/P and need the number that the interest table would give.
there is just one sum today and one later and you need the missing amount, rate or time.
you want to compare earning interest only on the original money with earning interest on past interest too.
the same amount is paid at the end of every period starting one period from now.
equal payments start today or after a delay and you know the first and last payment dates.
a diagram has different amounts at different times and one interest rate applies throughout.
the payment goes up or down by the same number of dollars each period.
you know the value today and the fixed dollar change each year and need the first payment.
the amount goes up or down by the same percentage each period.
you know the target amount and the percentage growth of deposits and need the first deposit.
a machine has a purchase price and resale value and you need the yearly savings required to cover the cost.
you know yearly savings and resale value and need the most you should pay today.
an equal payment continues forever and you want its value today.
you have a quoted annual rate and how often interest is added and need the actual growth over a year.
you have the actual growth over a year and want the quoted annual rate for a given compounding frequency.
payments and interest happen at different intervals, such as monthly payments with daily interest.
you need to know how long it takes for money to double.
you know the interest rate buyers require and want the price they should pay for a bond.
you know what a bond costs today and want the rate a buyer earns.
you need to split each loan payment into interest and repayment of the original debt.
the borrower increases each payment and you need the new payoff date and final payment.
you need a year-by-year comparison of losing a fixed dollar amount versus a fixed percentage of remaining value.
you know what an asset was worth on two dates and need its yearly percentage loss.
the interest rate changes over time and you want to see how the account grows.
you make deposits every three months that increase by a fixed amount and then take growing annual withdrawals.
you need a lookup table of factors for several different lengths of time at one rate.
you recognize a symbol and want to check what formula it stands for.
you need to accept or reject one project by comparing its cost today with what its future benefits are worth.
you have two alternatives and want to compare their value today or their equivalent yearly amounts.
you want to see how today’s value changes with interest and where it reaches zero.
you have a limited budget and a list of separate projects with different returns.
equal payments happen only every few periods even though interest is added each period.
you save only on weekdays while interest is added every day.
you save monthly and also have a yearly raise or a gift each year.
you have a quoted annual rate with a compounding frequency and need a future balance.
you want to compare advertised rates that add interest at different intervals.
you need to draw a timeline of payments and receipts or check the directions of the arrows.
you know the amount you want to have by a date and need the equal deposits that will get you there.
the same payment repeats for a few years, then changes to a new amount for another group of years.
both the interest rate and the amounts on the diagram change and you need the total at a chosen date.
you want to know how much to deposit now or regularly so later withdrawals are covered.
a project lasts forever and you need the cost today or a toll that pays for it.
you want a percentage loss that gives the same asset value as a fixed dollar loss after a given time.
an account has regular deposits, occasional extra deposits and fees that increase.
you save in only certain months or quarters each year and skip the rest.""".splitlines()))

def _when(c):
    return ('Use this when '+_WHEN[c]) if c in _WHEN else ''
SPECIFIC=_specific_tools()
ITEMS.extend((c,None) for c in SPECIFIC)
def title_of(item):
    c,q=item
    if q: return q.group+' • '+q.label+'   /   '+c.title
    return (c.cat+'   ' if c.cat.startswith('Q') else '')+c.title
def category(item):
    c,q=item
    if q: return 'Presets'
    if c in (AUTO,LOOSE) or c.cat.startswith('Q'): return 'Main Calculator'
    return c.cat
def search_items(query):
    words=query.lower().split()
    def score(j):
        c,q=ITEMS[j]
        title=title_of(ITEMS[j]).lower()
        long=' '.join([title,c.kw,c.cat,c.desc,_when(c),q.text if q else '']).lower()
        if getattr(c,'specific',False) and query.strip().lower()==title.split()[0]:return -1
        if not all(w in long for w in words): return 99
        return (4 if q else 0)+(0 if title.startswith(query.lower()) else 1 if all(w in title for w in words) else 2)
    return sorted((j for j in range(len(ITEMS)) if score(j)<99),key=score)

def cli():
    print('\nGENG 3130    |    Engineering economics    |    offline')
    print('Main Calculator   •   Enter numbers in order. Example   28000 5000 3000 10 15%')
    print('Enter amounts, durations and percentages in order with spaces. If a table lists money by year, begin with today and enter 0 for any year without a payment or receipt.')
    print('Use sample 1 to sample 8 for worked layouts, Q1–Q8 for guided practice, Enter for calculators, ? for help, q to exit.')
    def menu(ids):
        for j in ids: print(f'{j:>3}   {title_of(ITEMS[j])}')

    previous={}
    while True:
        s=input('\nNumbers from the question or topic > ').strip()
        example=re.fullmatch(r'sample\s*([1-8])',s,re.I)
        if example:
            j=int(example[1])-1
            print('Numbers   '+AUTO_EXAMPLES[j]+'\nChoices   '+TOPICS[j].options)
            for _,t in lines(auto_solve(dict(given=AUTO_EXAMPLES[j],_answers=TOPICS[j].options))): print(t)
            continue
        if (re.search(r'\d',s) and not s.isdigit() and not re.match(r'^[a-z]+\s*\d+$',s,re.I)) or s.lower() in ('auto',str(HOME)):
            given=input('Question numbers > ') if s.lower() in ('auto',str(HOME)) else s
            cli_auto(given)
            continue
        if s.lower() in ('exit','quit','q'): return
        if s in ('?','help'):
            for tag,t in GUIDE: print('\n'+textwrap.fill(t,84))
            continue
        if s.isdigit() and int(s)<len(ITEMS): j=int(s)
        else:
            ids=search_items(s)
            if not ids:
                print('No topic found. Try one keyword.')
                continue
            if len(ids)!=1 and not re.fullmatch(r'q[1-8]',s,re.I):
                menu(ids)
                continue
            j=ids[0]
        c,q=ITEMS[j]
        if c is AUTO:
            cli_auto(input('Question numbers > '))
            continue
        print('\n'+title_of((c,q))+'\n'+(_when(c)+'\n' if _when(c) else '')+c.desc)
        print('Enter keeps a displayed value. Use ! to clear one field, / to cancel, or = for the example on the first field.')
        if q: print(q.text)
        data=previous.get(j,example_values(c,q) if q else blanks(c)).copy()
        demo=False
        first=True
        for f in c.fields:
            if f.key not in active_keys(c,data): continue
            if f.hint: print('  '+f.hint)
            if f.kind=='choice': print('  '+'    '.join(f'{n+1} {a}' for n,a in enumerate(f.opts)))
            while True:
                val=input(f.label+(' (optional)' if getattr(f,'optional',False) else '')+' ['+str(data[f.key])+'] > ').strip()
                if val=='/' or (val=='=' and first): break
                if f.kind=='choice' and val:
                    if not val.isdigit() or not 1<=int(val)<=len(f.opts):
                        print('Pick a listed number.')
                        continue
                    val=f.opts[int(val)-1]
                if val: data[f.key]='' if val=='!' else val
                break
            if val=='/': break
            if val=='=' and first:
                demo=True
                data=example_values(c,q)
                break
            first=False
        else: val=''
        if val=='/': continue
        if not demo and c.contbtn: data['_cont']=input('Continuous compounding (y/N)? ').lower()=='y'
        if not demo and c is LOOSE: data['_answers']=input('Choices in order > ')
        previous[j]=data.copy()
        while True:
            try:
                r=calculate(c,data)
                print()
                for tag,msg in lines(r,q): print(('\n' if tag in ('head','ok','warn','hint') else '')+str(msg))
                if r.headers: print('\n'+'\n'.join(text_table(r)))
            except Exception as e:
                print(display_error(e))
                break
            if c is LOOSE or not r.results: break
            opt=input('\nChoices (groups with |) or Enter for menu > ').strip()
            if not opt: break
            data['_answers']=opt
            data['_target']=input('Result numbers [1 2 …] > ')

def cli_auto(given):
    print('Choices in order. For separate parts use | between lists. Keep one list if it has two correct choices.')
    mode='single' if input('Type 1 for multiple choice or press Enter for multiple select > ').strip()=='1' else 'multi'
    opts=input('Answer choices > ')
    if not opts.strip():return
    words=''
    while True:
        try:
            d=dict(given=given,_answers=opts,words=words,_mode=mode)
            r=auto_solve(d)
            for tag,t in lines(r): print(t)
            if r.picks:
                for k,(label,_) in enumerate(r.picks,1): print(str(k)+') '+label)
                pick=input('Number for matching wording, or Enter to skip > ').strip()
                if pick.isdigit() and 1<=int(pick)<=len(r.picks):
                    for _,t in lines(r.picks[int(pick)-1][1]):print(t)
        except Exception as ex:
            print(display_error(ex))
            return
        words=input('Optional words from the question to retry, or Enter to finish > ').strip()
        if not words: return

# Tk desktop UI. Headless machines can run every calculation with --cli.
class Desktop:
    def __init__(self,root):
        self.root=root
        root.title('GENG 3130 Pro    •    Engineering Economics')
        sw,sh=root.winfo_screenwidth(),root.winfo_screenheight()
        root.geometry(f'{min(1360,sw-46)}x{min(860,sh-95)}+15+25')
        root.minsize(min(870,sw-46),min(540,sh-95))
        self.dark=False
        self.swap=False
        self.j=None
        self.cache={}
        self.presets={j for j,(_,q) in enumerate(ITEMS) if q}
        self.pending=None
        self.ignore=False
        self.rail=False
        self.query=''
        self.style=ttk.Style(root)
        self.style.theme_use('clam')
        self.font='Segoe UI' if sys.platform=='win32' else 'Helvetica'
        self.setup()
        for key,fn in [('Control-f',self.find),('Escape',self.find),('Control-d',self.theme),('Control-t',self.table_first),
                       ('Control-k',self.cont),('Control-r',self.example),('Control-l',self.clear),('F1',self.help),
                       ('Control-Return',self.solve),('Control-b',self.toggle_nav)]:
            root.bind('<'+key+'>',lambda e,fn=fn:self.action(fn))
        for n in range(9):
            root.bind(f'<Control-Key-{n}>',lambda e,n=n:self.action(lambda:self.open(n if n else HOME)))
        root.bind_all('<MouseWheel>',self.wheel,add='+')
        root.bind_all('<Button-4>',self.wheel,add='+')
        root.bind_all('<Button-5>',self.wheel,add='+')
        self.open(HOME)

    def action(self,fn):
        fn()
        return 'break'

    def setup(self):
        self.bg,self.panel,self.ink,self.dim,self.accent,self.tone,self.edge,self.amber,self.input=(
            ('#101a24','#172532','#eef5fa','#a6b9ca','#64dec8','#193e40','#304557','#ffbf72','#101e2a') if self.dark else
            ('#eff3f7','#ffffff','#14283b','#506478','#006e61','#dcf5ee','#dae2eb','#a7560a','#f7f9fc'))
        self.root.configure(bg=self.bg)
        f=self.font
        self.style.configure('.',font=(f,10),background=self.panel,foreground=self.ink)
        self.style.configure('TCombobox',fieldbackground=self.input,foreground=self.ink,arrowcolor=self.ink,padding=5)
        self.style.map('TCombobox',fieldbackground=[('readonly',self.input)],foreground=[('readonly',self.ink)])
        self.root.option_add('*TCombobox*Listbox.background',self.input)
        self.root.option_add('*TCombobox*Listbox.foreground',self.ink)
        self.style.configure('Treeview',background=self.panel,fieldbackground=self.panel,foreground=self.ink,
                             rowheight=29,borderwidth=0,font=(f,10))
        self.style.map('Treeview',background=[('selected',self.tone)],foreground=[('selected',self.accent)])
        self.style.configure('Treeview.Heading',background=self.bg,foreground=self.ink,font=(f,10,'bold'))
        self.style.configure('TScrollbar',background=self.edge,troughcolor=self.panel,arrowcolor=self.dim,borderwidth=0,arrowsize=13)
        top=tk.Frame(self.root,bg='#10263a',padx=12,pady=10)
        top.pack(fill='x')
        self.btn(top,'Main Calculator',lambda:self.open(HOME),True).pack(side='left')
        self.btn(top,'Calculators',self.toggle_nav).pack(side='left',padx=6)
        tk.Label(top,text='GENG 3130',fg='#ffffff',bg='#10263a',font=(f,14,'bold')).pack(side='left',padx=15)
        tk.Label(top,text='Engineering economics',fg='#cddce9',bg='#10263a',font=(f,11)).pack(side='left')
        self.btn(top,'Light' if self.dark else 'Dark',self.theme).pack(side='right')
        self.btn(top,'Guide   F1',self.help).pack(side='right',padx=7)
        body=tk.Frame(self.root,bg=self.bg)
        body.pack(fill='both',expand=True,padx=9,pady=9)
        self.body=body
        self.nav=tk.Frame(body,bg=self.panel,padx=8,pady=10)
        if self.rail: self.nav.grid(row=0,column=0,sticky='nsew',padx=(0,8))
        body.rowconfigure(0,weight=1)
        body.columnconfigure(1,weight=9,minsize=260,uniform="panes")
        body.columnconfigure(2,weight=10,minsize=290,uniform="panes")
        self.caption(self.nav,'SEARCH   /   CTRL + F').pack(anchor='w',pady=(0,6))
        self.search=tk.StringVar(value=self.query)
        self.searchbox=self.entry(self.nav,self.search)
        self.searchbox.pack(fill='x',pady=(0,8),ipady=5)
        self.label(self.nav,'Try a topic like “payback” or a workbook code like PM9 or A3.',9,dim=True).pack(fill='x',pady=(0,5))
        self.searchbox.bind('<Return>',self.go_search)
        self.searchbox.bind('<Down>',self.go_search)
        self.search.trace_add('write',self.populate)
        self.tree=ttk.Treeview(self.nav,show='tree',selectmode='browse',takefocus=0)
        self.tree.column('#0',width=470,minwidth=136,stretch=False)
        self.tree.configure(height=1)
        self.nav.configure(width=258,height=400)
        self.nav.pack_propagate(False)
        self.tree.tag_configure('group',foreground=self.dim,background=self.bg,font=(f,9,'bold'))
        horiz=ttk.Scrollbar(self.nav,orient='horizontal',command=self.tree.xview)
        horiz.pack(side='bottom',fill='x')
        self.tree.configure(xscrollcommand=horiz.set)
        sb=ttk.Scrollbar(self.nav,orient='vertical',command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        sb.pack(side='right',fill='y')
        self.tree.pack(side='left',fill='both',expand=True)
        self.tree.bind('<ButtonRelease-1>',self.nav_click)
        self.tree.bind('<Return>',self.nav_enter)
        self.populate()
        self.left=tk.Frame(body,bg=self.panel,padx=13,pady=10)
        self.left.grid(row=0,column=1,sticky='nsew',padx=(0,8))
        self.right=tk.Frame(body,bg=self.panel,padx=12,pady=10)
        self.right.grid(row=0,column=2,sticky='nsew')
        self.status=tk.StringVar()
        self.status.set('Choose a topic')
        hdr=tk.Frame(self.right,bg=self.panel)
        hdr.pack(fill='x',pady=(0,8))
        self.tb=self.btn(hdr,'Table',self.popup)
        self.chart=self.btn(hdr,'Timeline',self.diagram)
        self.caption(hdr,'',self.status).pack(side='left')
        scroll=ttk.Scrollbar(self.right)
        scroll.pack(side='right',fill='y')
        self.actions=tk.Frame(self.right,bg=self.panel)
        self.out=tk.Text(self.right,bg=self.panel,fg=self.ink,insertbackground=self.ink,selectbackground='#347eaa',
            selectforeground='white',borderwidth=0,highlightthickness=0,width=1,height=1,wrap='word',padx=4,pady=4,
            yscrollcommand=scroll.set,spacing3=4,font=(f,11),takefocus=0)
        scroll.configure(command=self.out.yview)
        self.out.pack(fill='both',expand=True)
        for tag,size,color,bold,before in [('head',9,self.accent,1,12),('body',10,self.ink,0,3),('muted',10,self.dim,0,1),
                                            ('label',10,self.dim,0,7),('value',14,self.ink,1,0),('ok',14,self.accent,1,8),
                                            ('warn',13,self.amber,1,8),('hint',13,self.amber,1,8)]:
            self.out.tag_configure(tag,font=(f,size,'bold' if bold else 'normal'),foreground=color,spacing1=before,spacing3=3)
        self.out.tag_configure('ok',background=self.tone,lmargin1=6,lmargin2=6)
        self.out.tag_configure('hint',background=self.tone,foreground=self.accent,lmargin1=6,lmargin2=6,spacing1=10,spacing3=8)
        self.out.tag_configure('mono',font=('Consolas' if sys.platform=='win32' else 'Courier',10),foreground=self.dim)
        body.bind('<Configure>',self.resize)

    def resize(self,e):
        if e.widget is self.body:
            self.nav.configure(width=max(170,min(315,int(e.width*.22))))

    def btn(self,p,text,fn,main=False):
        return tk.Button(p,text=text,command=fn,font=(self.font,10,'bold'),relief='flat',bd=0,
            bg='#00796b' if main else self.bg,fg='white' if main else self.ink,
            activebackground='#08584e' if main else self.tone,activeforeground='white' if main else self.accent,
            padx=10,pady=6,highlightthickness=0,cursor='hand2',takefocus=0)

    def caption(self,p,text,var=None):
        return tk.Label(p,text=text,textvariable=var,bg=self.panel,fg=self.accent,font=(self.font,9,'bold'),anchor='w')

    def label(self,p,text,size=10,bold=False,dim=False):
        w=tk.Label(p,text=text,anchor='w',justify='left',bg=self.panel,fg=self.dim if dim else self.ink,
                 font=(self.font,size,'bold' if bold else 'normal'),wraplength=275)
        def reflow(e):
            width=max(120,e.width-6)
            if getattr(w,'last_width',None)!=width:
                w.last_width=width
                w.configure(wraplength=width)
        w.bind('<Configure>',reflow)
        return w

    def entry(self,p,var):
        return tk.Entry(p,textvariable=var,width=1,font=(self.font,11),bg=self.input,fg=self.ink,relief='flat',
                        highlightthickness=1,highlightbackground=self.edge,highlightcolor=self.accent,insertbackground=self.ink,
                        disabledbackground=self.bg,disabledforeground=self.dim,selectbackground='#347eaa',selectforeground='white')

    def populate(self,*_):
        self.query=self.search.get()
        self.tree.delete(*self.tree.get_children())
        ids=search_items(self.query)
        if not self.query and HOME in ids: ids=[HOME]+[j for j in ids if j != HOME]
        self.order=ids
        groups={}
        for j in ids:
            item=ITEMS[j]
            g=category(item)
            if g not in groups and not self.query:
                groups[g]=self.tree.insert('','end',text=g.upper(),tags=('group',),open=True)
            self.tree.insert(groups.get(g,''),'end',iid='s'+str(j),text=title_of(item))
        self.mark()

    def mark(self):
        key='s'+str(self.j)
        if self.j is not None and self.tree.exists(key):
            self.tree.selection_set(key)
            self.tree.see(key)

    def go_search(self,e):
        if self.order: self.open(self.order[0])
        return 'break'

    def nav_click(self,e):
        key=self.tree.identify_row(e.y)
        if key.startswith('s'): self.open(int(key[1:]))

    def nav_enter(self,e):
        if self.tree.selection():
            key=self.tree.selection()[0]
            if key.startswith('s'): self.open(int(key[1:]))
        return 'break'

    def toggle_nav(self):
        self.rail=not self.rail
        if self.rail: self.nav.grid(row=0,column=0,sticky='nsew',padx=(0,8))
        else: self.nav.grid_remove()

    def find(self):
        if not self.rail: self.toggle_nav()
        self.searchbox.focus_set()
        self.searchbox.select_range(0,'end')

    def save(self):
        if self.j is not None: self.cache[self.j]={k:x.get() for k,x in self.vars.items()}

    def theme(self):
        self.save()
        self.cancel()
        j=self.j
        self.j=None
        for w in self.root.winfo_children(): w.destroy()
        self.dark=not self.dark
        self.setup()
        self.open(j)

    def table_first(self):
        if self.c not in CALCS or self.c.notable: return
        self.swap=not self.swap
        self.tablebutton.configure(text='Table first' if self.swap else 'Exact first')
        self.solve()

    def cont(self):
        if self.c.contbtn: self.vars['_cont'].set(not self.vars['_cont'].get())

    def example(self):
        self.presets.add(self.j)
        data=example_values(self.c,self.q)
        if self.c is AUTO:data['_mode']='single'
        self.open(self.j,data)

    def load_sample(self,index):
        if index==0:
            self.example()
        elif 1<=index<=len(AUTO_EXAMPLES):
            self.presets.add(HOME)
            self.open(HOME,dict(blanks(AUTO),given=AUTO_EXAMPLES[index-1],_answers=TOPICS[index-1].options))
        elif 9<=index<9+len(QUIZ_SAMPLES):
            j=index-9
            name,given,words=QUIZ_SAMPLES[j]
            c=next(t for t in TOPICS if t.fn==QUIZ_FORMS[j])
            self.presets.add(HOME)
            answers=c.options or ('295000 312000 352531.62 391000' if j==2 else 'A B C D')
            self.open(HOME,dict(blanks(AUTO),given=given,words=words,_answers=answers,_mode='single' if j in (2,3) else 'multi'))

        elif 9+len(QUIZ_SAMPLES)<=index<9+len(QUIZ_SAMPLES)+len(PHOTO_EXAMPLES):
            title,given,answers,mode=PHOTO_EXAMPLES[index-9-len(QUIZ_SAMPLES)]
            self.presets.add(HOME)
            self.open(HOME,dict(blanks(AUTO),given=given,_answers=answers,_mode=mode))

    def clear(self):
        self.presets.discard(self.j)
        self.open(self.j,blanks(self.c))

    def open(self,j,data=None):
        self.save()
        self.cancel()
        self.ignore=True
        self.j=j
        self.c,self.q=c,q=ITEMS[j]
        self.mark()
        if data is None: data=self.cache.get(j,example_values(c,q) if q else blanks(c))
        for w in self.left.winfo_children(): w.destroy()
        if c is AUTO:data=dict({'_mode':'multi'},**data)
        self.vars={k:(tk.BooleanVar(value=x) if k=='_cont' else tk.StringVar(value=x)) for k,x in data.items()}
        self.boxes={}
        controls=tk.Frame(self.left,bg=self.panel)
        controls.pack(fill='x')
        self.btn(controls,'Clear',self.clear).pack(side='right')
        if c is AUTO:
            ex=ttk.Combobox(controls,state='readonly',width=24,
                values=['Simple machine cost']+[f'Q{i+1}   {t.title}' for i,t in enumerate(TOPICS[:8])]+[f'Q{j+17}   {a[0]}'+('   (practice choices)' if j in (2,3) else '') for j,a in enumerate(QUIZ_SAMPLES)]+[a[0] for a in PHOTO_EXAMPLES])
            ex.set('Examples')
            ex.bind('<<ComboboxSelected>>',lambda e:self.load_sample(ex.current()))
            ex.pack(side='right',padx=5)
        else:
            self.btn(controls,'Example',self.example).pack(side='right',padx=5)
        self.caption(controls,'INPUTS').pack(side='left')
        self.label(self.left,title_of((c,q)),14,True).pack(fill='x',pady=(6,2))
        foot=tk.Frame(self.left,bg=self.panel)
        foot.pack(side='bottom',fill='x',pady=(7,0))
        self.btn(foot,'Check choices      Enter' if c is AUTO else 'Calculate & match     ↵',self.solve,True).pack(side='right',fill='x',expand=c is AUTO)
        if c in CALCS and not c.notable:
            self.tablebutton=self.btn(foot,'Table first' if self.swap else 'Exact first',self.table_first)
            self.tablebutton.pack(side='left')
        self.canvas=cv=tk.Canvas(self.left,bg=self.panel,width=1,height=1,bd=0,highlightthickness=0)
        sc=ttk.Scrollbar(self.left,command=cv.yview)
        cv.configure(yscrollcommand=sc.set,yscrollincrement=15)
        sc.pack(side='right',fill='y')
        cv.pack(fill='both',expand=True)
        form=tk.Frame(cv,bg=self.panel)
        self.form=form
        idw=cv.create_window((0,0),window=form,anchor='nw')
        cv.bind('<Configure>',lambda e:cv.itemconfigure(idw,width=max(e.width-7,100)))
        form.bind('<Configure>',lambda e:cv.configure(scrollregion=cv.bbox('all')))
        if self.j in self.presets:
            self.label(form,'Example loaded • Clear before starting a new question.',9,True).pack(fill='x',pady=(2,3))
        if c is AUTO: self.auto_form(form,data)
        else:
            if _when(c): self.label(form,_when(c),10,True).pack(fill='x',pady=(2,5))
            self.label(form,c.desc,10,dim=not getattr(c,'specific',False)).pack(fill='x',pady=(0,4))
            if getattr(c,'specific',False):
                self.label(form,'Click Example to see a filled question. Enter 8 for 8%. Use positive prices and costs. For a list of money paid and received, copy the signs shown in the example.',9,dim=True).pack(fill='x',pady=(0,5))
            else:
                self.label(form,'Enter 8 for 8%. Separate a list with spaces. On a timeline, start with today, use 0 for a year with no money changing hands and use a minus sign for money you pay.',9,dim=True).pack(fill='x',pady=(0,5))
        if c.contbtn:
            tk.Checkbutton(form,variable=self.vars['_cont'],text='Continuous compounding',anchor='w',fg=self.ink,bg=self.panel,
                      selectcolor=self.input,activebackground=self.bg,activeforeground=self.ink).pack(fill='x')
        if c is not AUTO:
            for f in c.fields: self.make_field(f)
        if c.fields and c is not AUTO:
            tk.Frame(form,height=1,bg=self.edge).pack(fill='x',pady=(14,6))
            self.caption(form,'Main Calculator').pack(anchor='w')
            self.make_field(raw('_answers','Choices in order'+('' if c is LOOSE else '   ·   optional'),'',
                  'Separate values with spaces.' if c is LOOSE else ('Use | between groups. To keep letters, enter E. 4 F. 6 G. 7 H. 28.' if c.fn in QUIZ_FORMS else 'Spaces between options. Use | between groups. Letters restart at A.')))
            if c is not LOOSE:
                self.make_field(raw('_target','Result numbers   ·   optional','','Blank uses 1, 2, … in order. Enter 2 to match just result 2.'))
        for var in self.vars.values(): var.trace_add('write',self.changed)
        self.ignore=False
        self.setactive()
        self.solve()
        self.focusfirst()

    def make_field(self,f):
        p=self.form
        label=f.label+('   ·   optional' if getattr(f,'optional',False) and 'blank' not in f.label else '')
        self.label(p,label,10,True).pack(fill='x',pady=(8,3))
        var=self.vars[f.key]
        if f.kind=='choice':
            w=ttk.Combobox(p,values=f.opts,textvariable=var,state='readonly',width=1,font=(self.font,10))
            w.bind('<MouseWheel>',lambda e:'break')
            w.pack(fill='x')
        else:
            w=self.entry(p,var)
            w.pack(fill='x',ipady=5)
            w.bind('<FocusIn>',lambda e,w=w:self.enter_field(w))
        w.bind('<Return>',lambda e:self.action(self.solve))
        self.boxes[f.key]=w
        hint=f.hint
        if f.default and f.kind in ('raw','list','plist') and f.key not in ('_answers','_target'):
            hint=('Example   '+f.default.replace(', ',' ')) + ('   •   '+hint if hint else '')
        if hint: self.label(p,hint,9,dim=True).pack(fill='x',pady=(2,0))

    def focusfirst(self):
        for w in self.boxes.values():
            if isinstance(w,tk.Entry) and str(w['state'])!='disabled':
                w.focus_set()
                w.select_range(0,'end')
                return

    def enter_field(self,w):
        w.select_range(0,'end')
        cv=self.canvas
        top=cv.canvasy(0)
        h=cv.winfo_height()
        y=w.winfo_y()
        if y<top+24 or y+w.winfo_height()>top+h-15:
            cv.yview_moveto(max(0,y-46)/max(1,self.form.winfo_height()))

    def wheel(self,e):
        w=e.widget
        if not hasattr(w,'master'): return
        while w is not None and w!=self.left: w=w.master
        if w==self.left:
            self.canvas.yview_scroll(-3 if e.num==4 or e.delta>0 else 3,'units')
            return 'break'

    def setactive(self):
        keys=active_keys(self.c,{k:v.get() for k,v in self.vars.items()})
        for f in self.c.fields:
            if f.kind!='choice': self.boxes[f.key].configure(state='normal' if f.key in keys else 'disabled')

    def cancel(self):
        if self.pending is not None:
            self.root.after_cancel(self.pending)
            self.pending=None

    def changed(self,*args):
        if self.ignore: return
        self.cancel()
        self.setactive()
        if self.c is AUTO:
            self.render([('value','Press Enter after entering your choices'),('body','If there is one list of choices, keep it together. If parts (a) and (b) have different lists, click Add answer group for the second one.'),
                         ('head','QUICK CHECK'),('body','Keep the % on rates so the calculator can tell 8% from 8 years. Separate numbers with spaces. Dollar signs and commas like $30,000 are fine.'),
                         ('body','If the table lists money by year, enter a minus sign for what you spend and 0 for a year when nothing happens. For a table of machines or projects, copy one row at a time.'),
                         ('body','If the first try is ambiguous, add words from the question. You do not need to select a formula.')],'READY')
            return
        self.render([('muted','Inputs changed. Press Enter to calculate.')],'READY')
        if self.c is not LOOSE: self.pending=self.root.after(240,self.solve)

    def help(self):
        self.cancel()
        self.render(GUIDE,'GUIDE   /   ENTER TO RETURN')

    def solve(self):
        self.cancel()
        self.save()
        data=self.cache[self.j]
        if self.c is AUTO:
            self.show_auto(data)
            return
        if self.c.fields and not any(data[f.key] for f in self.c.fields if f.kind!='choice'):
            self.render([('value','When to use this calculator' if _when(self.c) or getattr(self.c,'specific',False) else 'Start with the requested quantity'),('body',_when(self.c) or self.c.desc),
                         ('body','Enter the givens or click Example. Use spaces between numbers and 8 for 8%.'),
                         ('head','FAST ACCESS'),('body','Search with Ctrl+F. Ctrl+1 through Ctrl+8 open the practice formats. Ctrl+0 opens Main Calculator.'),
                         ('body','Each calculator can also match answer choices. Use one group for each requested result.'),
                         ('body','F1 opens the full input guide. Enter recalculates. Clear starts a new problem.')],'READY')
            return
        try:
            r=calculate(self.c,data,self.swap)
            status='CHOICE MATCHING' if r.matches else 'CALCULATION'
            self.render(list(lines(r,self.q)),status,r)
        except Exception as e: self.render([('warn','Check inputs'),('body',display_error(e)),('muted','Click Example to see a complete setup.')],'INPUT NEEDED')

    def render(self,items,status,r=None):
        self.status.set(status)
        self.current=r
        self.actions.pack_forget()
        for child in self.actions.winfo_children(): child.destroy()
        self.tb.pack_forget()
        self.chart.pack_forget()
        if r and r.headers: self.tb.pack(side='right',padx=3)
        if r and r.diagram: self.chart.pack(side='right')
        self.out.configure(state='normal')
        self.out.delete('1.0','end')
        for tag,s in items: self.out.insert('end',str(s)+'\n',tag)
        if r and r.headers:
            self.out.insert('end','TABLE   /   open Table above to view all rows\n','head')
            for line in text_table(r)[:12]:
                if len(line)>64: break
                self.out.insert('end',line+'\n','mono')
        self.out.yview_moveto(0)
        self.out.configure(state='disabled')

    def window(self,title,w,h):
        win=tk.Toplevel(self.root,bg=self.panel)
        win.title(title+'   •   '+self.c.title)
        win.geometry(f'{min(w,self.root.winfo_screenwidth()-80)}x{min(h,self.root.winfo_screenheight()-125)}+35+50')
        win.bind('<Escape>',lambda e:win.destroy())
        return win

    def popup(self):
        data=as_rows(self.current)
        win=self.window('Table',990,550)
        tree=ttk.Treeview(win,show='headings',columns=list(range(len(data[0]))))
        for j,name in enumerate(data[0]):
            tree.heading(j,text=name)
            width=max(96,10*max(len(row[j]) for row in data[:500])+25)
            tree.column(j,width=width,minwidth=width,anchor='e')
        for row in data[1:]: tree.insert('','end',values=row)
        for axis in ('x','y'):
            b=ttk.Scrollbar(win,orient='horizontal' if axis=='x' else 'vertical',command=getattr(tree,axis+'view'))
            tree.configure(**{axis+'scrollcommand':b.set})
            b.pack(side='bottom' if axis=='x' else 'right',fill=axis)
        tree.pack(fill='both',expand=True)

    def diagram(self):
        z=self.current.diagram
        win=self.window('Cash flows',960,360)
        cv=tk.Canvas(win,bg=self.panel,highlightthickness=0)
        b=ttk.Scrollbar(win,orient='horizontal',command=cv.xview)
        b.pack(side='bottom',fill='x')
        cv.configure(xscrollcommand=b.set)
        cv.pack(fill='both',expand=True)
        axis=165
        step=max(86,10*max(len(fmt(x)) for x in z.cf))
        end=step*(z.n+1)
        cv.configure(scrollregion=(0,0,end,330))
        cv.create_line(15,axis,end-10,axis,fill=self.ink,arrow='last')
        scale=max(map(abs,z.cf)) or 1
        for t in range(min(z.n+1,2500)):
            x=step*(t+.5)
            f=z.cf[t] if t<len(z.cf) else 0
            y=axis-math.copysign(25+80*abs(f)/scale,f)
            if z.mark==t: cv.create_line(x,12,x,305,fill=self.dim,dash=(3,4))
            cv.create_text(x,axis+(14 if f>=0 else -14),text='t='+str(t),fill=self.ink)
            if f:
                col=self.accent if f>0 else self.amber
                cv.create_line(x,axis,x,y,fill=col,width=3,arrow='last')
                cv.create_text(x,y+(-14 if f>0 else 14),text=fmt(f),fill=col)
            if t<len(z.rates): cv.create_text(x+step/2,311,text=pc(z.rates[t],3),fill=self.dim)

    def keyword_help(self):
        self.cancel()
        self.render([
            ('value','Which words should I type?'),
            ('body','Read the last sentence first. What does it ask you to find? Type one short phrase below in the optional box. Add timing if stated, then press Enter. Your numbers stay in place.'),
            ('head','WHEN THERE ARE SEVERAL CORRECT CHOICES'),
            ('body','If a loan question asks for both parts of a payment, type principal and interest. Principal is the amount that pays down the loan. Interest is the amount the lender charges for that period. If the question only asks for one of them, type that word.'),
            ('body','If you make payments every three months but interest is added every month, try quarterly payments monthly compounding future worth. If you see yearly amounts and need their value today and as equal yearly payments, try present worth and annual worth.'),
            ('body','For a table showing a company’s sales and expenses, try income tax and net income for tax and the amount left over. For a product sales question, try units sold and profit.'),
            ('head','SAME NUMBERS, DIFFERENT QUESTIONS'),
            ('body','Numbers    1000 5 10%\nChoices      1610.51 620.92 750\nLeaving the words blank gives two possible answers.'),
            ('label','“How much do I need today to have $1,000 in five years?”'),
            ('body','Type  present worth  →  B   $620.92'),
            ('label','“What will $1,000 grow to in five years?”'),
            ('body','Type  future worth  →  A   $1,610.51'),
            ('head','WHEN TIMING CHANGES THE ANSWER'),
            ('body','“How much should I invest now to have $50,000 in five years at 8% compounded quarterly?”\nNumbers    50000 5 8%\nChoices      34029.16 33648.57 40000\nTyping  present worth  still leaves two options.'),
            ('label','Type  quarterly present worth  →  B   $33,648.57'),
            ('body','Other timing words include monthly, weekly and daily. If the first payment happens right away, add “first payment now”.'),
            ('head','REPAYING A LOAN OR SAVING UP?'),
            ('body','Numbers    5000 5 7%\nChoices      1000 1219.45 869.50 950'),
            ('label','Repay a $5,000 loan over five years'),
            ('body','Type  annual payment  →  B   $1,219.45'),
            ('label','Save up to $5,000 over five years'),
            ('body','Type  deposit  →  C   $869.50'),
            ('head','MORE WORDS YOU CAN USE'),
            ('body','Recover the original cost in years → payback\nValue of an asset after depreciation → book value\nDepreciation for one year → annual depreciation\nTotal depreciation so far → accumulated depreciation\nFind a project’s internal rate of return → IRR\nFor external return, copy precise ERR or approximate ERR exactly as requested.'),
            ('head','IF YOU ARE UNSURE'),
            ('body','Leave the box blank. For CHECK, compare the assumptions or click the wording that fits. For NO MATCH, clear the optional words and check signs and units. BEST FIT can still be wrong.'),
            ('muted','The Main Calculator recognizes keywords. Keep numbers in the first box and choices in the second. Skip complete sentences and avoid mixing different targets. Press Enter in the keyword box to return to results.')
        ],'KEYWORD EXAMPLES')

    def data_examples(self):
        self.cancel()
        self.render([
            ('value','How to enter a loan or a table'),
            ('body','You can load each example at the top. Q19 and Q20 have practice choices added to show how to enter the same table in a multiple-choice question.'),
            ('head','PHOTOS FROM THE REVIEW'),
            ('body','Scroll down in Examples to load the question using the last four digits of the image name. If there are no printed letters, A means the first choice, B the second and so on. Check the amount beside the letter.'),
            ('head','TWO MACHINES OR TWO ROADS'),
            ('body','Read across each row from left to right. Keep the % sign when upkeep rises by a percentage. In 0902, one machine’s cost rises by 10% each year and the other rises by $500. For 0904, enter the eight dollar choices and then A B for the roads, where A is the first column and B the second.'),
            ('head','COMPARING PROJECTS'),
            ('body','For 0901, A means the first project, B the second and C the third. Type CBA if the printed order is third, second, first. Include the ranking choices in order for both parts. For 0906, include the common life, then the price and yearly benefit for A and B, then the required rate. Copy the rates in the table from C onward, across each row. Skip question marks in that table.'),
            ('head','ANNUAL REVENUE THAT RISES EACH YEAR'),
            ('body','For 0905, enter years, initial price, yearly upkeep, first year’s revenue, yearly increase and final payment. All amounts below are in millions. The road length is not a cost.'),
            ('value','30 600 2.5 40 2 50'),
            ('head','IMPROVING THREE RATIOS'),
            ('body','In 0896 the three ratios alone cannot tell you which letter to choose. Enter them in order. In the choices box use payables for the option that sells equipment to pay accounts payable. You may use ? for the others. Paying with cash is different because that also reduces current assets.'),
            ('head','LOAN WITH MONTHLY PAYMENTS'),
            ('body','For a $10,000 loan at 9% with 60 monthly payments, enter 10000 9% 60 24 if the question asks about payment 24. Type monthly balance for what you still owe, principal for how much that payment reduces the debt or interest for the cost of borrowing in that payment.'),
            ('head','LOAN WITH PAYMENTS EVERY TWO WEEKS'),
            ('body','Copy the amount borrowed, the rates in the order given, total payments, years, payments per year, and the payment number for the unpaid balance.'),
            ('value','5000000 5.5% 7.5% 260 10 26 52'),
            ('body','The question says to use the second rate, which already accounts for how often interest is added. If interest is added daily, type daily in the words box to compare the two rates. With only the effective rate, enter 5000000 7.5% 260 10 26 52.'),
            ('head','HOW MANY YEARS SHOULD YOU COMPARE?'),
            ('body','If the three machines last 4, 6 and 7 years, enter 4 6 7. For the common length you get 84. If the question asks for the annual worth of model B, type model B in the words box. You will also see its own life of 6 years.'),
            ('head','TWO MACHINES AND ONE UNKNOWN RESALE PRICE'),
            ('body','Copy the first row of prices, the two lives, and the two yearly costs. Finish with the study length and the rate. This example assumes the first machine wears out at the end of the study and sells for zero.'),
            ('value','400000 600000 5 9 25000 35000 5 8%'),
            ('head','WHICH PROJECT SHOULD YOU CHOOSE?'),
            ('body','For each project, enter the price, yearly benefit, years and resale amount. Keep every 0 in a resale column. If the table has no resale column, use just three values per project. Put the rate at the end. For two projects, add the word project.'),
            ('value','300000 73000 6 0 300000 76000 7 0 5%'),
            ('head','BALANCE SHEET WITH MISSING CASH AND INVENTORY'),
            ('body','For the quiz layout, start with the two ratios, age, plant life, plant resale and equipment rate. Then copy the balance sheet across each row, starting with accounts payable because cash is blank. Skip blanks and calendar dates. Include the printed total for long-term liabilities.'),
            ('body','From the income statement, copy just three numbers in this order. Enter sales, income before extraordinary items and the last net income figure. For example, the last three numbers for 0894 are 6000000 891661 1191661. If the statement has no one-time gain, enter only sales and net income.'),
            ('body','If the missing item is common shares, type common shares in the words box. If it is retained earnings, type retained earnings. Otherwise the calculator compares both layouts with your choices. Check the explanation to see which one it used.'),
            ('body','The marked review examples use income before the one-time gain for return on equity. You can click Final net income to include it instead. In 0897 the question and the worked solution use different amounts, so the marked return does not follow from the question. The calculator leaves that part open.'),

            ('head','HOW TO ENTER THE ANSWERS'),
            ('body','Use one list per question part or per answer column. If letters continue from E, you can enter E. 4 F. 6 G. 7 H. 28. Without letters, use the amount and position shown. If no option agrees with the math, the calculated amount stays visible.'),
            ('muted','Your entries are still in place. Press Enter in the first box to see the results again.')
        ],'MAIN CALCULATOR EXAMPLES')

    def select_mode(self,mode):
        self.vars['_mode'].set(mode)
        for key,button in self.mode_buttons.items():
            button.configure(bg='#00796b' if mode==key else self.bg,fg='white' if mode==key else self.ink,
                             relief='sunken' if mode==key else 'flat')
        self.solve()

    def auto_form(self,form,data):
        bar=tk.Frame(form,bg=self.panel)
        bar.pack(fill='x',pady=(2,2))
        self.mode_buttons={}
        for key,title in [('multi','Multiple select'),('single','Multiple choice')]:
            on=data['_mode']==key
            b=self.btn(bar,title,lambda k=key:self.select_mode(k),on)
            b.configure(padx=3,relief='sunken' if on else 'flat')
            b.pack(side='left',expand=True,fill='x')
            self.mode_buttons[key]=b
        self.label(form,'Choose the heading printed on the question. Multiple select can have several correct answers. Multiple choice allows one.',9,dim=True).pack(fill='x',pady=(1,3))
        self.label(form,'1    Numbers from the question',11,True).pack(fill='x',pady=(4,2))
        self.label(form,'Copy the amounts, lengths of time and percentages in order. If you invest $1,000 for 5 years at 7.5%, type 1000 5 7.5%.',10,dim=True).pack(fill='x',pady=(0,5))
        self.auto_entry(form,'given')
        self.label(form,'2    Answer choices',11,True).pack(fill='x',pady=(8,2))
        self.label(form,'Type the choices in order with spaces between them. Keep one list together even if several answers can be correct. Use ? for a choice with no number so the other letters stay in place.',10,dim=True).pack(fill='x',pady=(0,5))
        self.answer_area=tk.Frame(form,bg=self.panel)
        self.answer_area.pack(fill='x')
        self.auto_rows=[]
        self.row_widgets=[]
        self.boxes['_answers']=None
        for val in data.get('_answers','').split('|'): self.add_row(val.strip(),opening=True)
        self.boxes['_answers']=self.row_widgets[0][1]
        row=tk.Frame(form,bg=self.panel)
        row.pack(fill='x',pady=(6,5))
        self.btn(row,'+ Add answer group',self.add_row).pack(side='left')
        self.label(form,'If each part has its own list, add one row per list. A new row starts at A. If it starts at E on the page, type E. 4 6 7 28 to keep E through H.',9,dim=True).pack(fill='x')
        tk.Frame(form,height=1,bg=self.edge).pack(fill='x',pady=11)
        self.label(form,'3    What is the question asking you to work out? (optional)',10,True).pack(fill='x',pady=(0,4))
        self.auto_entry(form,'words')
        self.label(form,'If you are unsure, leave this blank and press Enter. If it asks how much money you need today, type “present worth”. If it asks how much you will have later, type “future worth”.',10,dim=True).pack(fill='x',pady=4)
        self.btn(form,'How to enter a loan or a table',self.data_examples).pack(fill='x',pady=3)
        self.btn(form,'How to choose keywords  •  Worked examples',self.keyword_help).pack(fill='x',pady=3)
        self.label(form,'If a table lists money for each year, start with today. Suppose you pay $1,000 today, get $300 in year 1, nothing in year 2 and $900 in year 3. Enter -1000 300 0 900. The minus sign shows what you paid, and the zero keeps the $900 in year 3. For a table comparing machines, read across each row from left to right.',10,dim=True).pack(fill='x',pady=(8,4))

    def auto_entry(self,parent,key):
        w=self.entry(parent,self.vars[key])
        self.boxes[key]=w
        w.pack(fill='x',ipady=7)
        w.bind('<Return>',lambda e:self.action(self.advance_auto if key=='given' else self.solve))
        w.bind('<FocusIn>',lambda e:self.reveal(w))
        return w

    def advance_auto(self):
        self.solve()
        if getattr(self.current,'quiz',None):return
        if self.vars['given'].get().strip() and not self.vars['_answers'].get().strip(' |'):
            self.boxes['_answers'].focus_set()

    def reveal(self,w):
        cv=self.canvas
        if not cv.winfo_ismapped(): return
        y=w.winfo_rooty()-self.form.winfo_rooty()
        if y<cv.canvasy(0)+15 or y+w.winfo_height()>cv.canvasy(0)+cv.winfo_height()-5:
            cv.yview_moveto(max(0,y-56)/max(1,self.form.winfo_height()))

    def sync_rows(self,*_):
        self.vars['_answers'].set(' | '.join(s.get() for s in self.auto_rows))

    def add_row(self,value='',opening=False):
        if len(self.auto_rows)>=8: return
        row=tk.Frame(self.answer_area,bg=self.panel)
        row.pack(fill='x',pady=2)
        var=tk.StringVar(value=value)
        self.auto_rows.append(var)
        if len(self.auto_rows)>1:
            self.btn(row,'Remove',lambda:self.remove_row(row,var)).pack(side='right',padx=(5,0))
        w=self.entry(row,var)
        w.pack(side='left',fill='x',expand=True,ipady=7)
        w.bind('<Return>',lambda e:self.action(self.solve))
        w.bind('<FocusIn>',lambda e:self.reveal(w))
        self.row_widgets.append((row,w))
        var.trace_add('write',self.sync_rows)
        if not opening:
            self.sync_rows()
            w.focus_set()
            self.root.after_idle(lambda:self.reveal(w) if w.winfo_exists() else None)

    def remove_row(self,row,var):
        j=self.auto_rows.index(var)
        self.auto_rows.pop(j)
        self.row_widgets.pop(j)
        row.destroy()
        self.sync_rows()

    def narrow(self,s):
        self.vars['words'].set(s)
        self.solve()

    def choice_actions(self,r,offset=0):
        for w in self.actions.winfo_children():w.destroy()
        self.label(self.actions,'Select the wording you see',10,True).pack(fill='x')
        for tag,rr in r.picks[offset:offset+3]:
            btn=self.btn(self.actions,tag+'   →   '+rr.selections[0][1],lambda t=rr:self.show_pick(t))
            btn.configure(wraplength=300)
            btn.pack(fill='x',pady=1)
        if len(r.picks)>3:
            nxt=offset+3 if offset+3<len(r.picks) else 0
            self.btn(self.actions,'More choices' if nxt else 'First choices',lambda:self.choice_actions(r,nxt)).pack(fill='x')
        if self.vars['words'].get():
            self.btn(self.actions,'Try without the words',lambda:self.narrow('')).pack(fill='x')

    def show_pick(self,r):
        self.render(list(lines(r)),'YOUR SELECTION',r)
        self.actions.pack(side='bottom',fill='x',pady=5,before=self.out)
        self.btn(self.actions,'Show all interpretations again',self.solve).pack(fill='x')

    def show_auto(self,data):
        if not data.get('given','').strip():
            self.render(START,'HOW IT WORKS')
            return
        if not data.get('_answers','').strip(' |'):
            self.render([('value','Now enter the choices in box 2'),
                         ('body','If the options are A. $100, B. $125, C. $150 and D. none of these, type 100 125 150 ?.'),
                         ('body','For a ranking such as C > A > B, type CAB. For projects listed as choices, type their letters in order, for example A B C D.'),
                         ('body','The calculator checks numbers and project letters. You need to review any sentence you replaced with ? yourself.')],'NEXT STEP')
            return
        try:
            if any(not line.strip() for line in data['_answers'].split('|')):
                raise InputError('Fill each answer group or use Remove to delete an unused one.')
            r=auto_solve(data)
            self.render(list(lines(r)),'RESULT',r)
            if r.picks or r.chips or data.get('words') or getattr(r,'jump',None) is not None:
                self.actions.pack(side='bottom',fill='x',pady=5,before=self.out)
                if r.picks:
                    self.choice_actions(r)
                    return
                if r.chips:
                    self.label(self.actions,'Choose the words that match the question',10,True).pack(fill='x')
                    for name in r.chips[:3]:
                        self.btn(self.actions,name,lambda n=name:self.narrow(n)).pack(fill='x',pady=2)
                if data.get('words'):
                    self.btn(self.actions,'Try without the words',lambda:self.narrow('')).pack(fill='x',pady=2)
                if getattr(r,'jump',None) and not r.chips:
                    self.btn(self.actions,'Open calculator   /   '+ITEMS[r.jump][0].title,lambda:self.open(r.jump)).pack(fill='x',pady=2)
        except Exception as e:
            self.render([('warn','Check the values'),('body',display_error(e))],'INPUT NEEDED')

def selftest():
    """Offline regression checks. No original course files required."""
    total=0
    def check(passed,name):
        nonlocal total
        if not passed: raise AssertionError(name)
        total+=1
    def near(a,b,tol=1e-7):
        check(math.isclose(a,b,abs_tol=tol,rel_tol=1e-9),f'{a} vs {b}')
    def demo(j,**updates):
        c,q=ITEMS[j]
        data=example_values(c,q)
        data.update(updates)
        return calculate(c,data)
    for j,(c,q) in enumerate(ITEMS):
        for swap in (False,True):
            r=calculate(c,example_values(c,q),swap)
            check(bool(list(lines(r,q))) and (not r.headers or text_table(r)),title_of((c,q)))
            check(not TBL[0],'Rounding mode leaked')
    print(f'Ran {len(CALCS)} original calculators, {len(QUESTIONS)} presets, {len(TOPICS)} new topics and Advanced Calculator.')
    for tool in SPECIFIC[5:]:
        code=tool.title.split()[0]
        check(ITEMS[search_items(code)[0]][0] is tool,'Search for '+code)
        result=calculate(tool,example_values(tool))
        check(bool(result.results) and not getattr(result,'alerts',None),'Example for '+code)
    def specific_value(code,idx=0,**changes):
        c=ITEMS[search_items(code)[0]][0]
        return calculate(c,dict(example_values(c),**changes)).results[idx].x
    near(specific_value('A3'),6243.21878095238,0.0001)
    near(specific_value('PM9',2),20.495069125794318)
    near(specific_value('PM88',C1757='1200',C1758='2000',C1759='1000',C1760='600'),2)
    near(specific_value('PM96',C2026='40',C2027='8'),20)
    near(specific_value('PM97',1),800000)
    for c,expected in zip(SPECIFIC[:5],[500000*(1-1.06**-6)/(1-1.06**-10)*.05/(1-1.05**-6),8,8000,10,6243.2188]):
        near(calculate(c,example_values(c)).results[0].x,expected,0.0001)
    print('Verified the 124 workbook examples and five extra calculators.')
    marked=['AC','BG','DBB','EA','AE','EA','AA','DAD']
    for j,correct in enumerate(marked,1):
        r=demo(j)
        check(len(r.matches)==len(correct),f'Q{j} count')
        for z,letter in zip(r.matches,correct):
            check(z.status=='MATCH' and z.indexes==(LET.index(letter),),f'Q{j} match: {z}')
    print('All 18 marked selections matched in the eight guided practice setups.')
    flagged=0
    for j,(given,key) in enumerate(zip(AUTO_EXAMPLES,marked)):
        for flip in (False,True):
            groups=[g.split() for g in TOPICS[j].options.split('|')]
            options=' | '.join(' '.join(reversed(g) if flip else g) for g in groups)
            result=auto_solve(dict(given=given,_answers=options,words=''))
            if not flip: flagged+=sum(m.status=='CHECK' for m in result.matches)
            expected=[LET.index(ch) for ch in key]
            if flip:
                expected=[len(groups[min(k,len(groups)-1)])-1-n for k,n in enumerate(expected)]
            actual=[m.indexes[0] if len(m.indexes)==1 else -1 for m in result.matches]
            if len(groups)==1:
                actual.sort()
                expected.sort()
            check(actual==expected,f'Auto Q{j+1} reversed={flip} {actual} vs {expected}')
    print(f'Main Calculator matched all 18 selections without a topic ({flagged} flagged CHECK), including reordered tests.')
    multi=auto_solve(dict(given=AUTO_EXAMPLES[1],_answers=TOPICS[1].options))
    check('MULTIPLE IRRs' in [s for _,s in lines(multi)],'Explain shared IRR options')
    def ambiguous(words):
        return auto_solve(dict(given='1000 5 10',_answers='1610.51 620.92 750',words=words))
    r=ambiguous('')
    check(not r.matches[0].indexes and r.matches[0].status=='CHECK','Avoid forcing a tie')
    check(set(r.chips)=={'Present worth','Future worth'},'Offer choices in words')
    check(ambiguous('future worth').matches[0].indexes==(0,),'Choose future worth')
    check(ambiguous('present worth').matches[0].indexes==(1,),'Choose present worth')
    # Reordered choices, changed inputs, rounding and intentional uncertainty.
    check(demo(1,a='1200 2800',b='600 400',_answers='2 1 | 25% 75%').matches[1].indexes==(1,),'Different ratios')
    check(demo(1,_answers='0 .5 .9',_target='2').matches[0].indexes==(1,),'Single group targeting')
    check(demo(1,_answers='1 1').matches[0].status=='CHECK','Identical choices')
    check(demo(1,_answers='3 9').matches[0].status=='NO MATCH','No close choice')
    check(demo(1,_answers='-1 0 1').matches[0].indexes==(2,),'Signed choices')
    check(demo(1,_answers='-1 0').matches[0].status=='NO MATCH','No sign flips')
    check(demo(1,_answers='? 1').matches[0].indexes==(1,),'Letter placeholders')
    check(demo(5,_answers='10862265 10862333').matches[0].status=='CHECK','Conflicting rounding')
    check(demo(2,cf='20 -80 60',scope='All above −100%',_answers='0 50 200').matches[0].indexes==(0,),'Zero IRR retained')
    check(demo(0,am='30 30 -110 -110 40 130',rates='',ns='',_answers='66.850 4.206').matches[0].indexes==(1,),'Timeline inference')
    check(demo(0).matches[0].indexes==(0,),'Midterm default')
    for cf,expected in [([-100,220,-121],[.1]),([-100,230,-132],[.1,.2]),([0,-10,0,40,0],[1]),([-10,100],[9]),([-100,50],[-.5]),([500,-400,-900,0,1200],[])]:
        rs=all_rates(cf)
        check(len(rs)==len(expected),'IRR count')
        for x,y in zip(rs,expected): near(x,y)
    near(FA(0,15),15)
    near(PAg(.05,.05,10),10/1.05)
    near(AG(0,10),4.5)
    near(tabval(lambda:AF(.06,10)),.07587)
    check(tabval(lambda:AP(.0425,10)) is None,'Unavailable table factor')
    near(payback([-2500]+series('500x20~20')),4+380/580)
    near(payback([-110,121],.1),1.)
    check(payback([-5,1,2]) is None,'Never recovered')
    near(err_rates([20,-80,60],.12)[0],1/24)
    near(err_rates([20,-80,60],.12)[1],.0636)
    near(err_rates([-20,10,10,10,-5],.10)[1],1.5705**.25-1)
    near(err_rates([500,-400,-900,0,1200],.25)[0],(1200/618.75)**.5-1)
    near(demo(3,a='3700 8 200+150',b='4500 10 350+120',h='8').results[2].x,2605.71,.12)
    near(demo(6,p='350000',w='49399',n='10').results[0].table,65000)
    check(demo(8,a='483642 60000',b='575272 80000',n='15',i='10',rows='11 9 11 | 13 11 15 9 | 19 16 16 8 9 | 15 10.5 14 13 6 9.5').results[2].x=='F','Alternate do-nothing path')
    near(demo(10).results[0].table,6.25114155)
    near(demo(12).results[0].x,30/13)
    near(demo(13,data='175000 10 50000 15000',mode='Arithmetic (amount)',g='500').results[0].table,19196.15,.01)
    near(demo(14).results[0].x,14.97775176)
    near(demo(15).results[0].x,13050)
    near(demo(16).results[4].x,195510)
    near(demo(17).results[1].x,36)
    near(demo(18).results[0].x,6)
    near(demo(18).results[1].table,22155.5009626)
    near(demo(18,i='8',a='10000 2000 20',om='300x15~300').results[0].x,8)
    near(demo(19).results[0].x,800000)
    near(demo(19,cost='3000 10000',t='400000x4~50000',normal='500000 50000').results[0].x,400000)
    near(demo(20).results[1].x,9.528)
    near(demo(21).results[0].x,4655)
    near(demo(22).results[1].x,5600000)
    near(demo(24,method='Declining balance',p='2500000',d='7').results[0].x,2500000*.93**5)
    check(series('10x3~2 -5 0 6/12')==[10,12,14,-5,0,.5],'List syntax')
    check(series('$500,000 3,500,000')==[500000,3500000],'Grouped currency')
    for bad in ('abc','open(1)','9**999999999','1,2,3','2/0','4x9999999'):
        try: series(bad)
        except (ValueError,InputError,SyntaxError,ArithmeticError,TypeError): pass
        else: raise AssertionError('Bad value accepted: '+bad)
    # Main Calculator conventions, independent of the UI or the course PDFs.
    def expect(giv,choices,phrase,idx):
        for group,key in ((choices,idx),(choices[::-1],len(choices)-1-idx)):
            r=auto_solve(dict(given=giv,_answers=' '.join(group),words=phrase))
            check(len(r.matches)==1 and r.matches[0].indexes==(key,),phrase+' '+giv)
    expect('100000 5 6%',['134685.5','133822.56','130000'],'quarterly future',0)
    expect('8.5%',['8.5%','8.681%','8.87%'],'semiannual effective rate',1)
    expect('10000 24000 600 6%',['48','40','50','45'],'monthly',3)
    expect('800000 5% 15 100000',['100000','47598.6','50010'],'last payment',1)
    expect('20000 -80000 60000 12%',['6.36%','4.167%','200%'],'precise ERR',1)
    expect('20000 -80000 60000 12%',['6.36%','4.167%','200%'],'approximate ERR',0)
    expect('680000 310000 14000 72000 18000 26.5%',['370000','195510','266000'],'net income',1)
    expect('20 4% 1000 4',['7013','5000','6000'],'every 4 years',0)
    expect('5 20 1000000 4000000',['3250000','750000','3000000'],'book value',0)
    expect('20% 8% 10000 2000 300 300',['6','7','8','9'],'economic life',2)
    expect('5000 1.5% 26 8% 2%',['4496.94','4586.875','5000'],'quarterly bond due now',1)
    for giv,opt in [('1000 5 10','1610.51 620.92 750'),('50000 5 8%','34029.16 33648.57 40000')]:
        r=auto_solve(dict(given=giv,_answers=opt))
        check(not r.matches[0].indexes and len(r.picks)==2,'Unresolved timing')
        check({a.matches[0].indexes for _,a in r.picks}=={(0,),(1,)},'Two distinct actions')
    expect('250000 6 10000 4',['160000','90000','40000'],'accumulated depreciation',0)
    expect('1 10% 60',['1467655','21900','1107706'],'daily future worth',0)
    expect('250000 6 10000 1',['40000','210000','240000'],'annual depreciation',0)
    expect('100000 5 6%',['6%','6.136%','6.168%'],'nominal annual rate',0)
    check(len(search_items(''))==len(set(search_items(''))),'Unique desktop item IDs')
    r=auto_solve(dict(given='49399 10 350000 10 10%',_answers='18.57% 14.11% 13.53% 10%',words='IRR'))
    check(not r.matches[0].indexes and any('13.193' in txt for _,txt in r.extra),'Show exact rate when all answers miss')
    # Run the new formats through the same entry point as the main screen.
    def quick(given,opts='',words=''):
        return auto_solve(dict(given=given,_answers=opts,words=words))
    for j,(_,s,w) in enumerate(QUIZ_SAMPLES):
        c=next(c for c in TOPICS if c.fn is QUIZ_FORMS[j])
        main=quick(s,c.options,w)
        backup=calculate(c,example_values(c))
        for u,v in zip(main.results,backup.results):
            check(u.x==v.x,'Main input and labelled fields agree')
        check(main.quiz==backup.quiz,'New main input format')
    a=quick('2 5000000 5.5% 7.5% 260 10 26 260 52',TOPICS[-5].options,'daily')
    near(a.results[0].x,27053.26,.005)
    near(a.results[1].x,4266633.50,.005)
    check(bool(a.alerts) and [m.status for m in a.matches]==['NO MATCH']*2,'Inconsistent loan rates and choices')
    a=quick('4 6 7','A. 6 B. 28 C. 42 D. 84 | E. 4 F. 6 G. 7 H. 28','model B')
    check([m.headline.split('Choice ')[1][0] for m in a.matches]==['D','F'],'Printed letters')
    a=quick('4 6 7','6 28 42 84 | 4 6 7 28')
    check(a.matches[0].indexes==(3,) and not a.matches[1].indexes and 'Model B' in a.chips,'Ask which model')
    near(quick('400000 600000 5 9 25000 35000 8% 5 4').results[0].x,352531.62496)
    a=quick(QUIZ_SAMPLES[3][1])
    check(a.results[0].x=='C','Project by annual worth')
    near(a.results[3].x,28583.45591,.00001)
    a=quick(QUIZ_SAMPLES[4][1],TOPICS[-1].options)
    check([z.indexes for z in a.matches]==[(1,),(2,),(1,),(3,)],'Financial statement choices')
    near(a.results[4].x,750000)
    near(a.results[5].x,1500000)
    near(a.results[2].x,2.5)
    near(a.results[3].x,14.975861,.00001)
    near(quick('1000 5 10%',words='future worth').results[0].x,1610.51)
    near(quick('50000 5 8%',words='quarterly present worth').results[0].x,33648.5666554)
    near(quick('50000 6% 60',words='monthly payment months').results[0].x,966.64007647)
    # Check the complete letter set, including combined rows and explicit
    # labels. Never convert a conflicting pair into a single definite answer.
    def select(s,o,w='',mode='multi'):
        return auto_solve(dict(given=s,_answers=o,words=w,_mode=mode))
    for idx,(s,letters) in enumerate(zip(AUTO_EXAMPLES,marked)):
        opts=TOPICS[idx].options
        original=select(s,opts)
        check(''.join(v for k,v in original.selections)==letters,'Part labels')
        merged=select(s,opts.replace('|',' '))
        start=0
        expected=[]
        for k,part in enumerate(opts.split('|')):
            expected.extend(LET[start+LET.index(l)] for l in (letters if '|' not in opts else letters[k]))
            start+=len(part.split())
        check(sorted(v for k,v in merged.selections)==sorted(expected),'Combined choices')
        one=select(s,opts,mode='single')
        check(len(one.selections)<=1,'Only one selection allowed')
    for s,o,w,key in [
        ('300000 80000 20000 25%','50000 150000 125000 65000 220000','income tax and net income','AB'),
        ('100000 15000 3% 32%','6630 8500 21630 19000','new adopters and cumulative adopters','AC'),
        ('100000 50% 60% 75% 40% 2 7','9000 18000 76000 94000 126000','units sold and profit','BE'),
        ('10% 5 500000 6','29524.5 50000 295245 32805 350000 36930','','AC'),
        ('-1000 600 600 10%','41.32 50 23.81 600','present worth and annual worth','AC'),
        ('4 6 7','6 28 42 84 | E. 4 6 7 28','model B','DF'),
        ('4 6 7','6 28 42 84 4 6 7 28','model B','DF'),
        ('1000 5 10%','E. 1610.51 620.92 750','present worth','F'),
        ('12000 6 1 13%','2000 1560 1370 1440','principal and interest','BD'),
        ('12000 6 1 13%','2000 1560 1370 1440','principal','D'),
        ('12000 6 1 13%','2000 1560 1370 1440','',''),
        ('12000 6 1 13%','2000 1560 1370 1440','interest','B'),
        ('1000 5 10%','1610.51 620.92 750','',''),
        ('1000 5 10%','? 1610.51 620.92 750','future worth','B'),
        ('10000 9% 60 24','7473 6000 6528 7710','monthly balance','C'),
        ('2500 10 9%','158653 151930 154718 160058','quarterly payments monthly compounding future worth','D'),
        ('-2000 1000 1200 10%','220 132 300 274','minimum revenue','B'),
        ('400000 600000 5 9 25000 35000 5 8%','295000 312000 352531.62 391000','','C'),
        (QUIZ_SAMPLES[3][1],'A. D B. A C. B D. C','','D')]:
        m=select(s,o,w)
        check(''.join(v for k,v in m.selections)==key,'Exam format '+s+' '+w)
        check(bool(list(lines(m))),'Render exam result')
        if len(key)==1:
            check(''.join(v for k,v in select(s,o,w,'single').selections)==key,'Single choice '+s)
    for sample,key in zip(PHOTO_EXAMPLES,['BGLN','D','BGJ','C','EG','CH','A','BEJ','A','AJ','BF']):
        title,given,choices,mode=sample
        solved=select(given,choices,'',mode)
        check(''.join(letter for _,letter in solved.selections)==key,'Review image '+title)
        check(bool(list(lines(solved))),'Render '+title)
        if title.startswith('0897'):
            check(solved.matches[3].status=='NO MATCH','Keep conflicting income data unresolved')
            near(solved.results[16].x,9.52011,.0001)
            alt=select(given,choices,'final net income')
            check(alt.selections[-1]==(3,'P'),'Final net income alternate')
        if title.startswith('0894'):
            near(solved.results[16].x,11.15666,.0001)
        if title.startswith('0896'):
            check(not select(given,'A B C D E').selections,'No letter from ratios alone')
            check(select(given,'? payables ? ? ?').selections==[(0,'B')],'Reordered strategy')
    print(f'PASS   {total} automated checks. Desktop display is separate.')

def main():
    global tk,ttk
    if '--test' in sys.argv:
        selftest()
        return
    if '--help' in sys.argv or '-h' in sys.argv:
        print(__doc__)
        return
    if '--cli' not in sys.argv:
        try:
            import tkinter as tk
            from tkinter import ttk
        except ImportError:
            print('Tkinter is unavailable. Opening terminal mode.')
        else:
            try: root=tk.Tk()
            except tk.TclError: print('No desktop display. Opening terminal mode.')
            else:
                app=Desktop(root)
                root.mainloop()
                return
    try: cli()
    except (KeyboardInterrupt,EOFError): print()

if __name__=='__main__':
    main()
