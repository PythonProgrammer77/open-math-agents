#set document(title: "Axioms for the zeta function of a scheme", description: "Two characterizations over finite fields. MathOverflow 102729.")
#let ink = rgb("#182c42")
#let accent = rgb("#006c68")
#let mute = rgb("#456079")
#let pale = rgb("#eef7f5")
#let hair = rgb("#c4d4d9")
#let sans(body) = text(font: "DejaVu Sans", body)
#set page(paper: "us-letter", margin: (top: 62pt, bottom: 59pt, x: 56pt),
  header: context [
    #set text(size: 8.1pt, fill: mute)
    #sans[#link("https://mathoverflow.net/questions/102729")[MATHOVERFLOW  /  102729] #h(1fr) ALGEBRAIC GEOMETRY]
    #v(3pt)
    #line(length: 100%, stroke: 0.55pt + hair)
  ],
  footer: context [
    #line(length: 100%, stroke: 0.55pt + hair)
    #v(3pt)
    #set text(size: 8.3pt, fill: mute)
    #sans[Zeta functions over finite fields #h(1fr) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 12.65pt, fill: ink, lang: "en")
#set par(justify: true, leading: 0.65em, spacing: 1em)
#show heading.where(level: 1): it => block(above: 0pt, below: 10pt, text(size: 23pt, fill: ink, weight: "bold", it.body))
#show heading.where(level: 2): it => block(above: 13pt, below: 8pt, text(size: 15pt, fill: accent, weight: "bold", it.body))
#show link: it => text(fill: accent, it)
#show math.equation.where(block: true): set block(above: 0.75em, below: 0.75em)
#let boxnote(body) = block(width: 100%, fill: pale, stroke: (left: 2.2pt + accent), inset: (x: 13pt, y: 10pt), above: 10pt, below: 10pt, body)
#let spec = math.op("Spec")
#let AA = math.bb("A")
#let Fq = math.bb("F")
#let Q = math.bb("Q")
#let RR = math.bb("R")
#let labeltext(body) = text(fill: accent, weight: "bold", body)
#let qed = h(1fr) + text(fill: accent)[∎]

= Axioms for the zeta function of a scheme

Let $X$ be a finite-type scheme over $k = Fq_q$. Write $k_r = Fq_(q^r)$. The Hasse–Weil zeta function of $X$ is the formal series
$ Z_X (t) = exp(sum_(r >= 1) |X(k_r)| t^r / r). $
Which properties force this assignment? The first answer works over each finite field separately and makes no reference to the point counts of $X$. It requires no assumptions of smoothness, properness, reducedness or separatedness.

#boxnote[
  *Theorem 1.* Let $X mapsto F_X (t)$ be isomorphism invariant with values in $1 + t RR[[t]]$ and with all coefficients nonnegative. Then $F_X = Z_X$ for all $X$ if and only if the following three identities hold.
  #v(1pt)
  #grid(columns: (auto, 1fr), column-gutter: 12pt, row-gutter: 7pt,
    [#labeltext[Point]], [$F_(spec k) (t) = (1-t)^(-1)$.],
    [#labeltext[Excision]], [$F_X (t) = F_Y (t) F_(X without Y) (t)$ for every closed subscheme $Y subset.eq X$.],
    [#labeltext[Affine line]], [$F_(X times_k AA^1) (t) = F_X (q t)$.])
]

*Existence.* Point counts add under excision. Taking a product with the affine line multiplies the count over $k_r$ by $q^r$. These facts give the last two identities after exponentiation. A rational point gives $exp(sum_(r >= 1) t^r/r) = (1-t)^(-1)$. The defining exponential has nonnegative coefficients.

== Why points of large degree cannot contribute

Fix $n >= 1$. Suppose $X$ has no closed point of degree at most $n$, where $deg x = [kappa(x) : k]$. We claim that
$ F_X (t) equiv 1 quad (mod t^(n+1)). $

First consider an open subscheme $U$ supporting $M = q^n+1$ regular functions whose pairwise differences are units. Their graphs are disjoint closed copies of $U$ inside $U times_k AA^1$. Denote the open complement by $W$. Excision gives
$ F_U (q t) = F_U (t)^M F_W (t). $
For $1 <= j <= n$, put $a_j = [t^j] F_U (t)$. On the right we can select the degree-$j$ term from any one of the $M$ copies and constants from all other factors. Every remaining term is nonnegative. Thus $q^j a_j >= M a_j$, forcing $a_j = 0$.

If $X$ is nonempty, choose a closed point $x$. Its residue field has at least $M$ elements. Lift $M$ distinct elements to functions on an affine neighborhood and shrink it around $x$ until all pairwise differences are units. This gives the desired $U$. Repeat on the reduced closed complement. The process terminates because $X$ is Noetherian. Excision now proves the claim, since it also gives $F_emptyset = F_emptyset^2$ and hence $F_emptyset = 1$.

#pagebreak()
= Recovering the closed-point factors

For each $d >= 1$, set $P_d = spec k_d$ and let $c_d (X)$ be the number of degree-$d$ closed points of $X$. The residue field of such a point admits $d$ embeddings over $k$ into $k_r$ if $d divides r$ and none otherwise. Since $X(k_r)$ is finite by a finite affine cover, every $c_d (X)$ is finite and
$ |X(k_r)| = sum_(d divides r) d thin c_d (X). $

== A finite sum for each coefficient

Write $b_n (X) = n [t^n] log F_X (t)$. Excision makes $b_n$ additive. Remove the finitely many closed points of degrees $1$ through $n$ from $X$, with their reduced structures. The claim on page 1 makes $b_n$ vanish on the remainder. Hence
$ b_n (X) = sum_(d=1)^n c_d (X) b_n (P_d). $
The only unknowns are now $n$ numbers independent of $X$. The point and affine-line rules give $F_(AA^m) (t) = (1-q^m t)^(-1)$, so $b_n (AA^m) = q^(m n)$. Counting $k_n$-points of the same affine spaces gives a second expression for this value. Subtracting yields
$ sum_(d=1)^n c_d (AA^m) (b_n (P_d) - d thin bold(1)_(d divides n)) = 0 quad "for every" m >= 0. $

== Why affine spaces distinguish the degrees

Consider the polynomials $C_d (u)$ determined recursively by
$ C_d (u) = 1/d (u^d - sum_(e divides d, e < d) e thin C_e (u)). $
The point-count identity with $X = AA^m$ shows by induction that $c_d (AA^m) = C_d (q^m)$. Each $C_d$ has degree $d$ and leading coefficient $1/d$. The preceding linear combination of the $C_d$ vanishes at every $q^m$, so it is the zero polynomial. Distinct degrees give linear independence. Consequently
$ b_n (P_d) = d thin bold(1)_(d divides n) quad (1 <= d <= n). $
Substitution now gives $b_n (X) = sum_(d divides n) d thin c_d (X) = |X(k_n)|$. This holds for every $n >= 1$. Exponentiating proves $F_X = Z_X$. #qed

#boxnote[
  *For example,* at $n = 2$ the polynomials are $u$ and $(u^2-u)/2$. Writing $u^2$ in this basis gives coefficients $1$ and $2$. Thus each rational point contributes one to $b_2$, and each point of degree two contributes two.
]

#text(size: 10.4pt, fill: mute)[The disjoint-graph argument adapts the method in #link("https://arxiv.org/pdf/0907.0488")[Ellenberg and Larsen, _Positive motivic measures are counting measures_, Proposition 7]. Here positivity is imposed on ordinary series coefficients. The argument uses no multiplicativity for arbitrary products.]

#pagebreak()
= A characterization verified in Lean

The second characterization uses rational formal power series and specifies each closed point’s contribution. The file #raw("Zeta.lean") proves this result.

#boxnote[
  *Theorem 2.* For each $r >= 1$ let $w_r$ assign a rational number to every finite-type $k$-scheme. Write $P_x = spec kappa(x)$ and $d_x = [kappa(x) : k]$ for a closed point $x$ of $X$. Impose three rules.

  #labeltext[Support.] If no closed point of $X$ has degree dividing $r$, then $w_r (X)=0$.

  #labeltext[Normalization.] The value $w_r (P_x)$ is $d_x$ when $d_x divides r$ and zero otherwise.

  #labeltext[Excision.] For every closed point $x$, one has
  $ w_r (X) = w_r (P_x) + w_r (X without {x}). $

  There is exactly one assignment of the form
  $ F_X (t) = exp(sum_(r >= 1) w_r (X) t^r / r) $
  with these rules. It is the Hasse–Weil zeta function.
]

== Proof by removing one closed point at a time

A $k_r$-point is a $k$-morphism $spec k_r arrow.r X$. Its image is a closed point since the residue field embeds in the finite extension $k_r$ and $X$ is of finite type over $k$. The morphism factors uniquely through the spectrum of that residue field. For a given closed point $x$, the number of such factorizations with image $x$ equals the number of $k$-embeddings $kappa(x) arrow.r k_r$. Finite-field theory gives exactly the normalization above.

The remaining morphisms factor uniquely through the open complement. On each of finitely many affine charts a map from the coordinate ring into $k_r$ is determined by the images of finitely many algebra generators, so the point set is finite. This proves excision for the counts, and the description of their images gives support. Thus $w_r (X) = |X(k_r)|$ satisfies all three rules.

Conversely, induct on $|X(k_r)|$. If no closed point has degree dividing $r$, both sides vanish. Otherwise pick such a point $x$. Removing $x$ decreases the count by $d_x > 0$. The induction hypothesis determines the weight on the complement, and normalization and excision determine the weight on $X$. This proves uniqueness for every $r$ and hence for the series. #qed

== Scope of the verification

The Lean theorems #raw("SchemeZeta.characterization") and #raw("SchemeZeta.unique_assignment") prove Theorem 2. They include finiteness of the point sets, the excision bijection and the residue-field calculation. Theorem 1 is a separate written proof. Both characterize the assignment for a given scheme. The inverse problem of classifying rational functions that occur as $X$ varies is a different question.

#text(size: 10.4pt, fill: mute)[Sources · #link("https://mathoverflow.net/questions/102729")[Original question and discussion] · #link("https://lefttosolve.com/p/mo-102729")[Left to Solve statement] · #link("https://stacks.math.columbia.edu/tag/0477")[Stacks Project, Tag 0477]]
