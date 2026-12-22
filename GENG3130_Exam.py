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
    r=c.fn(v) if c in TOPICS else classic(c,v,swap)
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
        long=' '.join([title,c.kw,c.cat,c.desc,q.text if q else '']).lower()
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
        print('\n'+title_of((c,q))+'\n'+c.desc)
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
            self.label(form,c.desc,10,dim=True).pack(fill='x',pady=(0,4))
            self.label(form,'Rates use percent units (8 = 8%). Separate list values with spaces. For a timeline, keep 0 and use − for payments.',9,dim=True).pack(fill='x',pady=(0,5))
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
            self.render([('value','Start with the requested quantity'),('body',self.c.desc),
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
