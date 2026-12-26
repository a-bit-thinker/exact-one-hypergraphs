#set document(title: "The first failure of the divisor bound for exact-one hypergraphs and the growth of its discrepancy",
  author: "a-bit-thinker", date: datetime(year: 2026, month: 12, day: 26))
#let ink = rgb("#16283a")
#let accent = rgb("#00665e")
#let paper = rgb("#eff6f4")
#let linegrey = rgb("#c7d5d5")
#let mono(s, size: 9.3pt) = text(font:"DejaVu Sans Mono", size:size, s)
#let divider() = line(length: 100%, stroke: 0.55pt + linegrey)
#let running(s) = text(size:9pt, fill:accent, smallcaps(s))
#set page(paper:"a4", margin:(top:22mm, bottom:21mm, x:22mm),
  header: context [
    #running[Exact-one hypergraphs] #h(1fr) #running[Extremal combinatorics]
    #v(-3pt)#divider()
  ],
  footer: context [
    #divider()#v(-2pt)
    #text(9pt,fill:ink)[Preprint · 26 December 2026]
    #h(1fr)#text(9pt, fill:ink)[#counter(page).display("1 / 1", both: true)]
  ])
#set text(font:"Libertinus Serif",size:11.65pt,fill:ink,lang:"en")
#set par(justify:true, leading:0.58em, spacing:1.04em)
#show heading.where(level:1): set text(size:19pt, weight:"bold",fill:ink)
#show heading.where(level:2): set text(size:13pt, weight:"bold",fill:accent)
#show heading: set block(above:1.04em,below:0.53em)
#show link: it => text(fill:accent,it)
#let sub(s) = text(weight:"bold", fill:accent, s)
#let label(s) = text(size:10pt,weight:"bold",fill:accent,s)
#set table(stroke:none, inset:(x:5pt,y:3.6pt),fill:(x,y)=>if y==0 {paper})
#let project = "https://github.com/a-bit-thinker/exact-one-hypergraphs"
#let base = project + "/blob/main/"
#let code = base + "ExactOne/"
#let brian = "https://arxiv.org/abs/1908.10914v2"
#let ep = "https://epoch.ai/files/open-problems/ramsey-hypergraphs.pdf"
#let epoch = "https://epoch.ai/frontiermath/open-problems/ramsey-hypergraphs"
#let harmonic = "https://epoch.ai/files/open-problems/hypergraph-ramsey-gpt-5-4-pro-solution.pdf"
#let inc = "https://github.com/math-inc/FrontierMathOpen-Hypergraphs"
#let table-src = inc + "/blob/0f5a301e61492e0751a9ed8a04dc946f706941a5/paper/input.tex#L1022-L1040"
#let title-line(body) = block(above:0pt,below:10pt)[
  #set text(size:23pt,weight:"bold")
  #set par(justify:false,leading:0.29em)
  #body
]

#title-line[The first failure of the divisor bound\
for exact-one hypergraphs and the\
growth of its discrepancy]
#link(project)[#text(11pt,weight:"bold")[a-bit-thinker]] #h(10pt) #text(10.5pt)[26 December 2026]

#sub[Abstract.] Select any subfamily of edges of a hypergraph and count the vertices covered exactly once. Write $H(n)$ for the largest number of vertices among finite hypergraphs without isolated vertices for which this count never exceeds $n$. Removing private vertices in successive covers gives a sum of integer upper bounds. We determine when these bounds first become incompatible. A separate argument using just three successive covers shows that the combined loss grows at least linearly. A random construction gives the matching order of growth.

#block(fill:paper, width:100%, inset:(x:13pt,y:10pt))[
#sub[Theorem 1. The first strict inequality.] Put
$ D(n) = sum_(j=1)^n floor(n/j), quad Delta(n) = D(n) - H(n). $
Then $H(n) <= D(n)$ for every $n >= 1$, with equality through $19$. In particular
$ H(7)=16, quad H(20)=65 = D(20)-1. $
#sub[Theorem 2. The size of the discrepancy.] For every $n >= 1$,
$ n <= 840 Delta(n) + 1735. $
For all sufficiently large $n$, $Delta(n) <= 8 n$. Thus $Delta(n) = Theta(n)$.
]

== The finite question
The #link(ep)[question distributed by Epoch AI] asks for a hypergraph on at least 66 vertices with no partition of size 21. Its definition permits edges of different sizes. Theorem 1 rules out the requested example. It also corrects the value 17 printed for $H(7)$ on page 2 of that document. Section 1 gives both bounds at seven.

== Relation to earlier constructions
The #link(epoch)[general construction problem] already has a solution. The #link(harmonic)[harmonic construction] gives 65 vertices at twenty. The #link(table-src)[Math, Inc. construction table] also gives 16 vertices at seven and 65 at twenty. To prove optimality at twenty we show that adding even one vertex would force contradictory patterns in six covering edges. Constructions on 35 vertices at twelve and 58 at eighteen fill two gaps in the table of earlier cases.

== Why the scale of the gap matters
The leading term $H(n) tilde.op n ln n$ allows many different rates of growth for the gap. Rounding each summand down loses less than $n$ in total, so $D(n)=n ln n + O(n)$. Theorem 2 places $H(n)$ within a linear term of $n ln n$ and shows that a linear loss from $D(n)$ is unavoidable. It does not determine a limiting coefficient.

#divider()
#text(size:10pt)[
#sub[Verification.] The #link(project)[companion Lean 4 project] proves Theorem 1 and the inequality $n <= 840 Delta(n)+1735$ in Theorem 2. The probabilistic upper bound for $Delta(n)$ in Section 10 is a paper proof. See the last page for the proof map, references and disclosure.
]
#pagebreak()

= Counting private vertices

Describe each vertex by a row of zeros and ones, with a one for every incident edge label. Equal rows remain distinct vertices. Let $u(S)$ count rows meeting a set $S$ of labels in exactly one label. A partition in the finite question can use any set of vertices incident to exactly one selected edge. For a fixed $S$ the largest such set therefore has size $u(S)$. No row is empty, since isolated vertices are excluded.

Conversely, each label in a system of nonempty rows gives an edge consisting of the vertices that carry it. Delete empty edges and retain one copy of each repeated edge. Every vertex is still covered, and each selection of the retained edges was already a test of the rows. Thus it suffices to construct incidence systems. There is no restriction on the number of edges in the upper bounds.

== 1. A witness for every surviving edge

Choose an inclusion-minimal set of labels covering all the rows. Each label has a private row meeting this set only there, since otherwise we could omit the label. Remove one such row per label, restrict to the chosen labels and repeat. The chosen sets are nested. At step $j$ each surviving label has $j$ distinct witnesses from the steps so far, all still private on the current label set. Witnesses for different labels are distinct as well. If $p_j$ labels remain, then $j p_j <= n$. Exactly $p_j$ rows are removed at this step. No step beyond $n$ can be nonempty. Thus the total vertex count is
$ sum_(j=1)^n p_j <= sum_(j=1)^n floor(n/j) = D(n). $

#block(fill:paper,width:100%,inset:10pt)[
#sub[Seven.] The bound reads $H(7) <= 7+3+2+1+1+1+1=16$. To attain it take disjoint examples with limits three and four on five and eight vertices, respectively, as in the table of Section 6. Add three vertices belonging to every edge. One selected edge scores at most $4+3=7$. Two or more score at most $3+4=7$, as the new vertices cease to score.
]

#sub[If there were 66 vertices at twenty,] every step would attain its bound. The first two steps remove 20 and 10 rows. Write $X$ for the ten remaining labels and use $u$ for the score of the 36 remaining rows. Then
$ u(S) <= 20 - 2 abs(S) quad (S subset.eq X). #h(12pt) (1) $
The subtracted term counts earlier witnesses. There is no empty row, and the test $S=X$ rules out singletons. The next inclusion-minimal cover has six labels. The contradiction below uses only these ten columns and the 36 rows. We can now change covers while keeping the original rows fixed.

== 2. What a small selection misses
For $S subset.eq X$, let $M(S)$ count the rows missed by $S$. Summing the changes after removing one label at a time gives
$ sum_(i in S) (M(S without {i})-M(S)) = u(S) <= 20-2abs(S). #h(12pt) (2) $
If every $(s-1)$-set misses at least $b$ rows, (2) gives $s(b-M(S)) <= 20-2s$ for every $s$-set $S$. By integrality, $M(S) >= b+2-floor(20/s)$. Starting with $M(emptyset)=36$ gives the following bounds.

#table(columns:(2fr, ..(1fr,)*7),align:(left,..(center,)*7),
  table.header([#label[Labels tested]], [0],[1],[2],[3],[4],[5],[6]),
  [Minimum required],[36],[18],[10],[6],[3],[1],[0],
  table.hline(stroke:0.5pt+linegrey))
#pagebreak()

= Six columns leave two patterns

Project all 36 rows onto any cover $A$ of six columns. For $Y subset.eq A$, the number of projected rows contained in $Y$ is $C(Y)=M(A without Y)$. Let $e(Y)$ be the excess over the lower bound $a_(abs(Y))$, where
$ (a_0,a_1,a_2,a_3,a_4,a_5,a_6)=(0,1,3,6,10,18,36). $
For $r=6-abs(Y)>0$, substituting into (2) gives
$ sum_(i in A without Y) e(Y union {i}) <= r e(Y) + (20 mod r). #h(12pt) (3) $
Here $a_(abs(Y)+1)-a_(abs(Y))=floor(20/r)-2$ by the preceding table. Every excess is nonnegative. The same inequality holds for every six-cover, since only (1) was used.

== 3. Which small rows are present?
A label with just one private row is *ordinary*. The others are *special*. All six labels have at least one private row. At $Y=emptyset$, (3) leaves at most two extra private rows. Thus there are at least four ordinary labels.

At an ordinary singleton $e=0$ and $r=5$. Since five divides 20, every pair containing that label has $C=3$. Each special therefore has exactly two private rows. In a pair of ordinary labels, the two private rows leave room for exactly one pair row. A mixed pair has no pair row. Applying (3) once more, now with $r=4$, gives $C=6$ on every triple since every triple contains an ordinary label.

Subtract the counts on proper subsets. A triple of ordinary labels has three private rows and three pairs, so the triple itself never occurs. A triple with one special and two ordinary labels has four private rows and one pair, so the triple occurs once. A four-set with one special and three ordinary labels consequently contains at least $5+3+3=11$ rows.

#table(columns:(2fr,1.3fr,1.3fr),align:(left,center,center),
  table.header([#label[Exact support]], [#label[All ordinary]], [#label[One special]]),
  [Singleton],[1],[2],
  [Pair],[1],[0],
  [Triple],[0],[1],
  table.hline(stroke:0.5pt+linegrey))

#sub[If there is a special label,] take that label together with two ordinary labels. Their triple has slack zero. Its three extensions to four-sets have total slack at most two by (3). Extending by any further ordinary label costs at least one unit. There can therefore be only four ordinary labels, hence exactly two specials.

Both ordinary extensions use exactly one unit. Extending by the second special uses none. This holds for every choice of the initial triple. A four-set with one special thus contains exactly eleven rows. Since all eleven are already on proper subsets, no row projects to that four-set itself. Four-sets with both specials contain exactly ten rows.

#block(fill:paper,width:100%,inset:11pt)[
#sub[An invariant of two columns.] In a cover with specials, two ordinary labels miss exactly 10 rows. A mixed pair misses exactly 11. Their complementary four-sets contain two and one specials respectively. Crucially, $M({i,j})$ is a property of the two columns in the original system. It stays fixed as we change the other four columns.
]

We call a cover of six ordinary labels *A-type* and a cover with two specials *B-type*. In either case at most two labels are special. The facts proved above are all we need about the larger rows.
#pagebreak()

= Exchanging a covering edge

An outside label $d$ *marks* a row when that row contains $d$. If $d$ marks the private row $W_i$ of an ordinary label $i$, then $A_i=(A without {i}) union {d}$ is a cover. Only $W_i$ could be lost and it becomes the sole private row of $d$.

== 4. Excluding A-type covers
Suppose $A$ has six ordinary labels. Denote the unique row projecting to each pair by $W_(i j)$. Suppose $d$ marks both $W_i$ and $W_j$ for distinct $i,j$. We claim $A_i$ is A-type.

In $A_i$ the label $j$ is ordinary, since $W_j$ projects to the pair $d j$ and a mixed pair is impossible. Suppose $h$ is special there. It is distinct from $d,j$. The old $W_(j h)$ must carry $d$ to avoid the forbidden mixed pair $j h$ in $A_i$. It therefore projects to $d h$ in $A_j$, forcing $h$ to be ordinary there. In $A_i$ choose another ordinary label $k$ outside $d,j$. The pair $d k$ misses 10 rows by Section 3, so $k$ cannot be special in $A_j$ either. The old $W_(k h)$ must carry $d$ to avoid a mixed pair in $A_i$. In $A_j$ it now gives the triple $d k h$ of ordinary labels, which is impossible. This proves the claim.

The crucial changes of support are shown below under the temporary assumption that $h$ is special in $A_i$. Juxtaposition denotes a set of labels.

#table(columns:(1fr,1.55fr,1.55fr),align:(left,center,center),
  table.header([#label[Original row]], [#label[On $A_i$]], [#label[On $A_j$]]),
  [$W_j$],[$d j$],[$d$],
  [$W_(j h)$],[$d j h$],[$d h$],
  [$W_(k h)$],[$d k h$],[$d k h$],
  table.hline(stroke:0.5pt+linegrey))

#sub[Two marks force six.] For $k$ distinct from $i,j$, the row $W_(i k)$ cannot carry $d$. It would give a triple in $A_j$, which is A-type by symmetry. In $A_i$ this row becomes private to $k$, so $W_k$ must carry $d$. Thus all six private rows are marked. No pair row can be marked, since one can swap at a third label and obtain a forbidden triple.

Each private row needs an outside mark, as the full ten-label system has no singleton. There are only four outsiders, so one $d$ marks at least two private rows and hence all six. Now fix *any* $i$. The private rows of $A_i$ are $W_i$ and the five $W_(i j)$ for $j!=i$. On all nine labels other than $i$, at most two of these six rows can remain private by (1). The three additional labels thus mark at least four of them between them. One such label $b$ marks two, hence all six.

Back in $A$, this $b$ marks $W_i$ and a pair row $W_(i j)$. It cannot mark any other $W_j$, since two marks on private rows prohibit every pair mark. Each of the six choices of $i$ needs a distinct outsider. Only four are available, excluding A-type covers.

== 5. The remaining case
All covers of six labels are now B-type. A swap at an ordinary $i$ preserves the types of all five shared labels. Indeed, both covers contain four ordinary labels in a union of size seven. Choose a common ordinary label. By the invariant in Section 3, pairing it with any other shared label determines that label's type in both covers.

If $d$ marks the private row of $i$, it cannot mark any private row of a special $h$. The swap would give a mixed pair. Nor can it mark the private row of another ordinary $j$. Take a third ordinary $k$. The row projecting to $h i k$ must carry $d$, or swapping at $i$ gives the mixed pair $h k$. But swapping at $j$ now gives a four-set $d h i k$ with one special, forbidden by Section 3. The four ordinary private rows require four different outsiders, leaving none for the special private rows. This excludes 66. $square$
#pagebreak()

= Constructions through twenty
== 6. Combining smaller examples

Use disjoint blocks, each carrying a smaller example. Block $i$ has limit $c_i$ and $b_i$ vertices. Describe each additional vertex by a nonempty set $R$ of block indices. It belongs to every edge of the designated blocks and no others. For a selection touching exactly the blocks in $S$, the count is bounded by
$ sum_(i in S)c_i + #h(2pt) \# {R : abs(R inter S)=1}. #h(10pt) (4) $
A row spanning several blocks can score only if exactly one of those blocks is touched. Even then, selecting two labels in that block prevents it from scoring. This explains why (4) is an upper bound. Each block has at least one edge and every vertex is covered. The total number of vertices is the sum of the $b_i$ plus the number of additional vertices, with multiplicities.

#sub[At twenty,] use five blocks of four labels. Inside each block, take the four singleton rows, two disjoint pairs and two copies of the whole block. This gives eight vertices with limit four. Selecting one label scores four. Selecting more turns off the two full rows and scores at most two vertices on each of the disjoint pairs together with its singletons. Between blocks, use all ten pairs once and all five four-sets three times each. The number of vertices is $5 dot 8+10+15=65$. With $s$ blocks touched, exactly $s(5-s)$ pair rows and $3s binom(5-s,3)$ four-block rows meet the touched blocks once. Their sum fits the allowance in (4).

#table(columns:(2.7fr,..(1fr,)*6),align:(left,..(center,)*6),
  table.header([#label[Blocks touched]], [0],[1],[2],[3],[4],[5]),
  [Two-block rows],[0],[4],[6],[6],[4],[0],
  [Four-block rows],[0],[12],[6],[0],[0],[0],
  table.hline(stroke:0.5pt+linegrey),
  [Allowance $20-4s$],[20],[16],[12],[8],[4],[0],
  table.hline(stroke:0.5pt+linegrey))

#sub[At twelve,] split six blocks of limit two into two groups of three. Each inner block contributes three vertices, one on each singleton and one on the pair. Use each pair within groups once, the complement of each cross-group pair once, and two copies of the entire six-set. This gives $18+6+9+2=35$. With one touched block the outer count is 10. With two it is 8 in either arrangement. Three touched blocks give 0 or 6 according as they fill one group or split across both. For $s>=4$, only pairs score and at most two per untouched block.

#sub[At eighteen,] use nine blocks of limit two. The 31 outer rows below are decimal masks with the low bit representing the first block. The maximum number scoring at exactly $s$ touched blocks, for $1<=s<=9$, is $18-2s$. The 512 checks give $9 dot 3+31=58$ vertices.

#block(fill:paper,width:100%,inset:10pt)[
#mono[9 18 36 59 68 86 96 125 129 136 172 183 211 223 234 258]\
#mono[272 285 295 335 361 378 398 433 446 453 472 483 500 511 511]
]

#table(columns:(2.4fr,..(1fr,)*10),align:(left,..(center,)*10),
  table.header([#label[Touched]], ..range(10).map(str)),
  [Outer maximum], [0],[16],[14],[12],[10],[8],[6],[4],[2],[0],
  table.hline(stroke:0.5pt+linegrey))

These three examples use exactly $n$ labels. The upper bound in Section 1 applies to any number of edges. Every example has distinct edges, since each retains one private singleton row per label.
#pagebreak()

= A table of small certificates

Start at one with a single edge containing one vertex. Read the table in increasing order, inserting the examples at 12, 18 and 20 from Section 6. In each row use the earlier example with limit $c_i$ inside block $i$. Each decimal mask describes one additional vertex as in (4). Repeated masks count separately.

#table(columns:(27pt,36pt,101pt,1fr),align:(center,center,left,left),
  fill:(x,y)=>if y==0 {paper} else if calc.even(y) {rgb("#f5f8f9")},
  inset:(x:4pt,y:4.55pt),
  table.header([#label[$n$]], [#label[$H(n)$]], [#label[Block limits $c_i$]], [#label[Outer masks]]),
  [2], [3], [#mono[1 1]], [#mono[3]],
  [3], [5], [#mono[1 2]], [#mono[3]],
  [4], [8], [#mono[2 2]], [#mono[3 3]],
  [5], [10], [#mono[2 3]], [#mono[3 3]],
  [6], [14], [#mono[2 2 2]], [#mono[3 5 6 7 7]],
  [7], [16], [#mono[3 4]], [#mono[3 3 3]],
  [8], [20], [#mono[4 4]], [#mono[3 3 3 3]],
  [9], [23], [#mono[2 2 2 3]], [#mono[3 5 6 11 13 14 14 15 15]],
  [10], [27], [#mono[2 2 2 4]], [#mono[3 5 6 7 11 13 14 15 15 15]],
  [11], [29], [#mono[5 6]], [#mono[3 3 3 3 3]],
  [13], [37], [#mono[1 12]], [#mono[3]],
  [14], [41], [#mono[4 4 6]], [#mono[3 3 3 5 6 7 7 7 7 7 7]],
  [15], [45], [#mono[2 2 2 2 2 2 3]], [#mono[6 10 12 17 31 33 39 48 57 62 77 83 86 89 103 105 106]\
#mono[116 120 127 127 127]],
  [16], [50], [#mono[2 2 2 2 2 2 2 2]], [#mono[15 17 24 36 43 54 66 76 87 97 122 125 130 133 158]\
#mono[168 179 189 201 212 219 231 238 240 255 255]],
  [17], [52], [#mono[2 2 2 3 4 4]], [#mono[3 5 6 11 13 14 21 25 30 35 42 45 52 52 55 55 59 59]\
#mono[61 62 63 63]],
  [19], [60], [#mono[2 2 2 3 4 6]], [#mono[3 5 6 11 13 14 19 23 25 26 28 31 46 47 47 49 50 55]\
#mono[58 61 61 63 63 63]],
  table.hline(stroke:0.5pt+linegrey))

#sub[Reproducing the check.] In each case the size equals $sum_i H(c_i)$ plus the length of the mask list. For (4) it suffices to do the following, where $M$ is the list and $k$ the number of blocks. Bits are numbered from zero.

#block(fill:paper,width:100%,inset:9pt)[
#mono("for S in range(2**k):",size:9.7pt)\
#h(20pt)#mono("inner = sum(c[i] for i in range(k) if (S >> i) & 1)",size:9.7pt)\
#h(20pt)#mono("outer = sum((S & R).bit_count() == 1 for R in M)",size:9.7pt)\
#h(20pt)#mono("assert inner + outer <= n",size:9.7pt)
]
The largest block check has 512 choices. The #link(base+"examples/witnesses.py")[independent Python program] goes further. It expands all twenty examples and tries all 2,097,150 selections of their edges. This verifies attainability. The exclusion of larger hypergraphs follows from the separate upper bounds in Sections 1–5.

#block(fill:paper,width:100%,inset:10pt)[
#sub[Conclusion of Theorem 1.] Each construction through nineteen has exactly $D(n)$ vertices. The construction at twenty has 65, and Sections 2–5 exclude $D(20)=66$. Hence $20$ is the least positive $n$ with $Delta(n)>0$. The complete formal statement is #link(base+"ExactOne.lean")[#mono[first_failure]]. $square$
]
#pagebreak()

= How three covers force a linear loss

== 7. An exchange that forces pairs
At each round of Section 1 choose a cover of *minimum cardinality* among the labels still available. Let $P_j$ be the labels chosen at step $j$. Remove one private row per label as before. Use empty covers after the rows run out. The score $u_j$ on the remaining rows satisfies
$ u_j(S)+j abs(S) <= n quad (S subset.eq P_j). #h(12pt) (5) $
Each label in $S$ still has one distinct witness from every round through $j$. We compare three such bounds. Put
$ A=P_6, quad B=P_7, quad C=P_8, quad I=A without B, quad J=B without C, $
$ t=n-6 abs(A), quad s=n-7 abs(B), quad v=n-8 abs(C). $

#sub[Goal.] We will prove $abs(J) <= t + 2s + 2v$. The labels discarded from $B$ cannot all disappear without some unused capacity in these three rounds.

Call a label *extra* at a round if it has a private row left after the removal. Write $E_B,E_C$ for these sets at rounds seven and eight. Applying (5) to the entire cover gives $abs(E_B) <= s$ and $e:=abs(E_C) <= v$. Keep
$ K = B without (E_B union E_C), quad h = abs(B without K) <= s+e. $
In particular $J subset.eq K$. A private row left at $B$ would require its label to stay in $C$.

Say $i in I$ *marks* $x in K$ if the private row removed for $x$ at $B$ contained $i$ at $A$. If the same $i$ marks distinct $x,y$, then some row projects to the pair ${x,y}$ at $B$. Indeed, replacing $x,y$ by $i$ in $B$ would give a smaller cover unless it missed a row. Any missed row projects to a nonempty subset of ${x,y}$ at $B$. Both singleton possibilities are ruled out because the unique private rows carry $i$. The pair row survives the removal at $B$. This argument needs minimality in cardinality. We will also use it one round later.

== 8. One matching with a shared allowance
For $X subset.eq I$ let $N(X)$ consist of the labels of $K$ marked by some member of $X$. Test $B union X$ in (5) at round six. At least $abs(K)-abs(N(X))$ private rows score. Rearranging gives
$ abs(N(X)) >= 6 abs(X) - s - h. $

Give each $i in I$ six requests. Each request may use any of the labels it marks in $K$ or any of the same $s+h$ dummy places. For any nonempty subfamily of requests, take $X$ to be its set of origins. The number of neighbors is $abs(N(X))+s+h >= 6 abs(X)$, at least the size of the subfamily. Hall’s marriage theorem supplies a matching. Remove the dummy assignments. What remains is a family of disjoint groups $T_i subset.eq K$ of size at most six. Every pair within a group occurs as a row at $B$, by the exchange in Section 7.

Let $d$ count unused places in the groups, so $d=sum_(i in I)(6-abs(T_i))$, and let $U$ count unassigned labels in $K$. The matching gives
$ d <= s+h <= 2s+e, quad U = abs(K) - 6 abs(I) + d = t-s-h+d <= t. #h(10pt) (6) $
#pagebreak()

= Counting the surviving pairs

== 9. The cost of a discarded label
A group $T_i$ contains at most one member of $J$, since $C$ must cover every pair row. Let $G$ index groups meeting $J$, and $Z subset.eq G$ the ones of size six. Write $X$ for the $abs(Z)$ discarded members of these full groups. Apply the mark rule from $B$ to $C$. Let $M$ consist of the labels in $C without E_C$ marked by some member of $X$. Testing $C union X$ at round seven gives
$ 7 abs(Z) <= v+e+abs(M). #h(12pt) (7) $
Indeed, at least $abs(C)-e-abs(M)$ private rows score in that test.

Each label of $M$ lies in $K$. An extra row left at $B$ would already be a private row at $C$ meeting no discarded member, contradicting uniqueness. In a group meeting $J$, each survivor’s pair with the discarded member becomes private at $C$. Thus a survivor in $M$ must see that very member in $X$ and its group belongs to $Z$. Each group in $Z$ has five survivors, all with the same mark, since they belong to $K$.

Let $Y$ index groups disjoint from $J$ that meet $M$, and put $L=sum_(i in Y)abs(T_i)$. Since $J$ and $M$ are disjoint, unassigned labels need be counted only once in their combined size. Thus
$ abs(J) <= U+abs(G), quad abs(J)+abs(M) <= U+abs(G)+5 abs(Z)+L. $
Add the inequalities and use (7) to obtain
$ 2 abs(J) <= 2U+2(abs(G)-abs(Z))+v+e+L. #h(12pt) (8) $

#sub[Omit one marked member of each group in $Y$ from $C$.] Each omission in $T_i$ exposes $abs(T_i)-1$ scoring pairs within that group. It also exposes five pairs to survivors of a full group in $Z$. Indeed, the omitted label and those five survivors have a common mark in $X$, so the exchange in Section 7 forces each pair at $C$. These pair rows survive removal at round eight. The five survivors stay selected. Different omissions count different rows because each scoring pair has just one omitted end.

There are at least $e$ further scoring private rows, as the omissions avoid $E_C$. By (5),
$ L+4 abs(Y)+e <= v+8 abs(Y). $
Each group indexed by $G without Z$ lacks at least one place. The groups indexed by $Y$ lack $6 abs(Y)-L$ places in all. Consequently
$ 2(abs(G)-abs(Z))+L <= 2d+3(L-4 abs(Y)) <= 2d+3(v-e). $
Using (6) in (8) now gives $2 abs(J) <= 2t+4s+4v$, as claimed.

#block(fill:paper,width:100%,inset:10pt)[
#sub[Back to the divisor sum.] Since $56 abs(J) = n-8s+7v$, we obtain $n <= 56t+120s+105v$. Write $q_j=floor(n/j)-abs(P_j)$. The unused capacity at round $j$ is
$ n-j abs(P_j) = j q_j + (n mod j). $
For rounds six, seven and eight the coefficients of $q_j$ are $56 dot 6$, $120 dot 7$ and $105 dot 8$, each at most 840. Remainders contribute at most $56 dot 5+120 dot 6+105 dot 7=1735$. For a maximizing example, $sum_(j=1)^n q_j = Delta(n)$ and later $q_j$ vanish. Hence $n <= 840 Delta(n)+1735$. $square$
]
#pagebreak()

= A matching order of growth

== 10. Many vertices with small exact-one scores
We give a probabilistic proof that $H(n) >= n ln n - 7n$ for all sufficiently large $n$. All logarithms are natural. This section is separate from the Lean proofs.

#sub[Random rows.] Take $m=floor(n/16)$ labels. For each $1 <= r <= m$, independently generate a Poisson number of rows of mean
$ lambda_r = n/r (1-r^(-1/3)). $
Choose each such row uniformly and independently from the $r$-element sets of labels. Coincident rows are distinct vertices. The factor $1/r$ spreads the rows across sizes. The factor $1-r^(-1/3)$ leaves room for fluctuations in every selection of edges.

#sub[One selection.] Fix a nonempty set of $s$ labels and put $p=s/m$. Let $R$ be the position of the first selected label in a uniform random permutation of all $m$ labels. Its first $r$ entries form a uniform $r$-set. Conditional on exactly one selected entry there, that entry is equally likely at any of the $r$ positions. Hence a row of size $r$ scores with probability $r Pr(R=r)$.

Independently keeping each Poisson sample with its scoring probability gives a Poisson count. By independence across sizes, the total score $W$ for this selection is Poisson with mean
$ mu = sum_(r=1)^m lambda_r r Pr(R=r) = n (1-bb(E)[R^(-1/3)]) <= n (1-p^(1/3)). $
Indeed $Pr(R>r) <= (1-p)^r$ by sampling without replacement, so $bb(E)R <= 1/p$. Jensen’s inequality for the decreasing convex function $x^(-1/3)$ gives the last bound.

#sub[All selections.] Put $a=p^(1/3)$. If $a=1$, the score is zero. Otherwise apply Markov’s inequality to $exp(theta W)$ with $theta=-ln(1-a)$. Using the Poisson moment formula gives
$ Pr(W>n) <= exp(mu (e^theta-1)-theta n)
  <= exp(n(ln(1-a)+a)) <= exp(-n p^(2/3)/2). $
There are at most $(e/p)^s$ sets of this size. On $0<p<=1$ the maximum of $p^(1/3) ln(e/p)$ is $3e^(-2/3)<2$. Hence their number is at most $exp(2m p^(2/3))$. Since $m<=n/16$ and $p>=1/m$, a union bound over all sizes bounds the probability of any failure by
$ m exp(-(3n)/8 m^(-2/3)) = o(1). $

#sub[Total number of vertices.] The row count $T$ is Poisson. Integral comparison gives
$ bb(E)T = n sum_(r=1)^m (1/r - 1/r^(4/3)) >= n(ln(m+1)-4) >= n(ln n-ln 16-4). $
Its variance equals its mean and is $O(n ln n)$. By Chebyshev’s inequality, $T>=bb(E)T-n/5$ with probability tending to one. Since $ln 16 + 4 + 1/5 < 7$, there is a realization with at least $n ln n - 7n$ rows and no failure. Section 1 converts this system to a hypergraph.

Finally $D(n) <= n(1+ln n)$ by the harmonic sum estimate. Thus $Delta(n) <= 8n$ eventually. Along with Section 9 this proves $Delta(n)=Theta(n)$. $square$
#pagebreak()

= Proof map and references

== Reading the formalization
The #link(project)[public repository] uses Lean 4.35.0 and Mathlib v4.35.0. In #link(code+"Hypergraph.lean")[#mono[Hypergraph.lean]], admissibility quantifies over families of subsets of a vertex type. The set #mono[sizes n] contains every attainable finite order. The statement #mono[IsGreatest (sizes 20) 65] asserts both existence at 65 and the upper bound for every admissible example. The file #link(base+"ExactOne.lean")[#mono[ExactOne.lean]] defines $H$ from these maxima and collects the results.

#table(columns:(1.03fr,1.20fr,1.12fr),align:(left,left,left),
  inset:(x:4pt,y:5pt),
  fill:(x,y)=>if y==0 {paper} else if calc.even(y) {rgb("#f5f8f9")},
  table.header([#label[Argument]], [#label[Source]], [#label[Selected declaration]]),
  [Private witnesses], [#link(code+"Peeling.lean")[#mono[Peeling]]], [#mono[peel]],
  [Covers at twenty], [#link(code+"Twenty/Final.lean")[#mono[Twenty/Final]]], [#mono[upper_twenty]],
  [Extremal sizes], [#link(code+"Hypergraph.lean")[#mono[Hypergraph]]], [#mono[exact_seven, exact_twenty]],
  [Small examples], [#link(code+"Table.lean")[#mono[Table]]], [#mono[through_nineteen]],
  [Hall matching], [#link(code+"Growth/Assign.lean")[#mono[Growth/Assign]]], [#mono[assign_lists]],
  [Three covers], [#link(code+"Growth/Three.lean")[#mono[Growth/Three]]], [#mono[three_slacks]],
  [All budgets], [#link(code+"Growth/Loss.lean")[#mono[Growth/Loss]]], [#mono[size_loss]],
  table.hline(stroke:0.5pt+linegrey))

Run #link(base+"check.sh")[#mono[./check.sh]] from the repository root with Elan, Git and Python 3.10 or later. It builds the library, checks the statements in #link(base+"Check.lean")[#mono[Check.lean]], reports their axioms, replays the project modules in the kernel and compares the independent witness counts against the saved table. The Lean proofs use no output from the Python program.

#sub[Source and reproduction instructions.]\
#link(project)[#mono(project)]

== Sources and earlier work

#sub[1.] Will Brian and Paul B. Larson, #link(brian)[_Choosing between incompatible ideals_], arXiv:1908.10914v2 (2019), Sections 3–4. The hypergraph formulation and the harmonic upper bound motivate the integer count in Section 1.

#sub[2.] Epoch AI, #link(ep)[_A Ramsey-style Problem on Hypergraphs_], pp. 1–2. We compare the displayed value at seven with the definition in that document. We have no evidence about the cause of the discrepancy in its reported search.

#sub[3.] GPT-5.4 Pro, #link(harmonic)[_Harmonic t-ary constructions for hypergraphs with no large exact-one partition_], archived by Epoch AI. See also #link(epoch)[the account of the solution elicited by Kevin Barreto and Liam Price]. The construction gives the leading asymptotic and a 65-vertex example at twenty.

#sub[4.] Math, Inc., #link(inc)[_FrontierMathOpen-Hypergraphs_], Lean formalization and #link(table-src)[finite construction table], revision #mono[0f5a301]. The table gives examples of orders 16, 34, 57 and 65 at budgets 7, 12, 18 and 20 respectively.

#divider()
#text(size:10pt)[
#sub[Disclosure.] This preprint was prepared under the GitHub account #link(project)[a-bit-thinker]. The search, proofs, formalization and exposition used AI assistance, including GPT-6.3-Astra. It has received no external peer review. No claim of priority is made.
]
