// Manuscript with two generated SVG figures.
#let title = "Unbiased Candidate Selection with Finite Labels and Shared Randomness"
#set document(title: title, date: none)
#let ink = rgb("#142B3D")
#let bodyink = rgb("#16232C")
#let green = rgb("#006960")
#let muted = rgb("#485D6A")
#let hair = rgb("#BECDD1")
#let tint = rgb("#EDF5F4")
#let tiny(it) = text(size:8.8pt, fill:muted, it)
#set page(paper:"a4",margin:(top:24mm,bottom:23mm,left:25mm,right:25mm),
 header:context if counter(page).get().first()>1 [
   #tiny[UNBIASED CANDIDATE SELECTION] #h(1fr) #tiny[Finite labels and shared randomness]
   #v(-3pt)#line(length:100%,stroke:0.45pt+hair)
 ],
 footer:context [
   #line(length:100%,stroke:0.45pt+hair)
   #v(-2pt)#tiny[Manuscript for review · December 2026] #h(1fr)
   #tiny[#counter(page).display("1 / 1",both:true)]
 ])
#set text(lang:"en",font:"Libertinus Serif",size:11.8pt,fill:bodyink)
#set par(justify:true,leading:0.71em,spacing:0.99em)
#show heading.where(level:1): it => block(above:0pt,below:13pt)[#text(weight:"bold",size:17.2pt,fill:ink,it.body)]
#show heading.where(level:2): it => block(above:13pt,below:7pt)[#text(weight:"bold",size:12.7pt,fill:green,it.body)]
#show math.equation.where(block:true): set block(above:0.72em,below:0.72em)
#set math.equation(numbering:"(1)")
#show link: set text(fill:green)
#let labeltext(t) = text(weight:"bold", fill:green, t)
#let thm(name,body)=block(width:100%,above:10pt,below:10pt,fill:tint,stroke:(left:1.5pt+green),inset:(x:11pt,y:9pt))[
  #labeltext(name) #h(.2em) #body
]
#let caption(t) = block(width:100%,above:5pt,below:11pt)[
 #set text(size:9.9pt,fill:muted)
 #set par(leading:0.52em)
 #t
]
#let tbl(cols,..cells)=block(width:100%,above:10pt,below:4pt)[
 #set text(size:10.25pt)
 #table(columns:cols,stroke:(x:none,y:0.42pt+hair),align:center+horizon,
   inset:(x:2.5pt,y:5pt),fill:(i,j)=>if j==0 {ink}else if calc.odd(j) {rgb("#F2F6F7")}else{white},..cells)
]
#let hd(it)=text(fill:white,weight:"bold",size:9.75pt,it)
#let EE=math.bb("E")
#let PP=math.bb("P")
#let done=box(text(fill:green)[$square$])
#let proof=emph[Proof.]
#let Efix=$R_"fix"$
#let Epub=$R_"pub"$

#text(size:9.3pt,fill:green,weight:"bold",tracking:1.1pt)[PROBABILITY AND INFORMATION THEORY]
#v(6pt)
#block[
 #set par(leading:0.28em,justify:false)
 #text(size:23pt,fill:ink,weight:"bold")[Unbiased Candidate Selection with\
 Finite Labels and Shared Randomness]
]
#v(2pt)
#line(length:100%,stroke:0.8pt+green)
#v(2pt)
#labeltext[Abstract.] A selector must output a sample from a prescribed law. It can return one of $k$ independent proposals, or draw a replacement. How much does it lose if each proposal reveals only one of $m$ labels? We allow the encoder and selector to know both laws, and require the output marginal to be exact. We characterize the worst loss relative to full information by approximating $x^k$ with a polygonal curve whose first segment is horizontal. A fixed stochastic encoder corresponds to one partition. A shared random seed permits a mixture of partitions. For fixed $k>=2$, the respective minimax losses are asymptotic to $(k-1)/(2k m^2)$ and $(k-1)/(3k m^2)$. The same values hold in the worst case whether or not a replacement that coincides with a proposal counts as a hit. For every $k>=2$, sharing randomness improves the minimax value exactly when $m>=3$. With two proposals and three labels the loss falls from 4% to about 3.76351%. We determine the unique optimal partition law and the cost of restricting its support. We also quantify the cost of a specific projection for three successive draws without replacement.

#v(16pt)
= 1. Why randomize the encoding rule?

In speculative decoding, a small model proposes tokens for which the system may have already computed continuations. Returning a proposed token may let the system reuse that work. Changing the probability of the token can change the generated text. An exact verifier may change how it selects the token as long as the resulting law is the one specified by the target model.

Take two independent draws from five equally likely classes. The selector sees only a low, medium, or high label for each draw. It takes the higher label and breaks ties in favor of the first position. Before the draws, a fair coin selects one row of Table 1 for both positions.

#tbl((1.18fr,0.94fr,1.18fr,0.94fr,0.75fr,0.75fr,0.75fr,0.75fr,0.75fr),
 hd[Coin],hd[Low],hd[Medium],hd[High],hd[Class 1],hd[Class 2],hd[Class 3],hd[Class 4],hd[Class 5],
 [Heads],[1],[2, 3],[4, 5],[4%],[16%],[16%],[32%],[32%],
 [Tails],[1, 2],[3, 4],[5],[8%],[8%],[24%],[24%],[36%],
 table.cell(colspan:4)[*Target after mixing*],[6%],[12%],[20%],[28%],[34%])
#caption[*Table 1.* Label assignments on the left and output probabilities on the right. The two rules select class 1 on one and two of the 25 equiprobable ordered pairs, respectively. Its marginal is therefore $3/50$.]

Every draw of the coin leads to a direct return. Neither row alone gives the target law. In Section 6 we show that even a fixed encoder with private randomness cannot always return a proposal for this target. The distinction is whether the encoder and selector can change rules together while meeting the marginal constraint on average.

The general argument starts from a simple event. If a set of tokens has proposal mass $x$, all $k$ proposals land in it with probability $x^k$. To return a proposal on that event, the selector must spend target probability on the set. A label can obscure where the set ends. This replaces parts of the curve $x^k$ by straight lines. Changing the label boundaries moves the largest errors to different places. The main challenge is to realize this averaging effect while matching the target probability of every token.

#pagebreak()
= 2. Model and benchmark

Fix a finite alphabet $V$ and probability vectors $p$ and $q$ on $V$. The target is $p$. There are $k>=2$ proposals $X_1,...,X_k$, drawn independently from $q$, with replacement. All probabilities refer to one fixed context. A valid protocol returns $Y$ with $PP(Y=i)=p_i$ for every $i$. This constraint averages over the proposals and all protocol randomness. It does not prescribe the conditional law given a particular list.

== 2.1. The information available to the selector

Both sides know $p$ and $q$. A row-stochastic matrix $R$ maps a proposal to one of $m>=1$ labels. For a *fixed encoder*, the same matrix is used at all positions, with independent private coins, including when a token occurs twice. The matrix may depend arbitrarily on the two laws. The selector observes the ordered labels $Z_1,...,Z_k$. It chooses one of two actions.

- *Direct return.* Name a position and return the token there, without a subsequent decision.
- *Replacement.* Generate a token using any distribution that may depend on the entire label list.

The selector can randomize. It cannot inspect the hidden tokens or the private encoder coins. In the *shared model*, an independent public seed selects the matrix and the decision rule for the entire round. Conditional on the seed, all positions still use one matrix and independent private coins. Only the average over seeds has to give $p$. Requiring each seed to be valid separately would eliminate any advantage of mixing. Section 9 shows why allowing distinct matrices at distinct positions changes the problem.

Write $A$ for the probability of direct return and $H=PP(Y in {X_1,...,X_k})$ for the hit probability. A replacement may also hit. For example, when $p=q$, returning the first position always works, whereas drawing independently from $p$ can hit with $A=0$.

== 2.2. The full-information optimum

Let $alpha(p,q)$ be the maximum hit probability when the selector sees all proposals. Put $F(x)=x^k$ and write $p(S),q(S)$ for subset masses. The standard transport benchmark [1–3] is
$ D:=1-alpha(p,q)=max_(S subset.eq V) {F(q(S))-p(S)}. $ <cut>

Indeed, if all proposals fall in $S$, any hit must use target mass in $S$. For equality, send flow from the source to each ordered list with capacity equal to its probability, then through unbounded edges to its members, then to the sink with capacities $p_i$. For tokens $S$ on the source side, the lists that can stay there have total mass $F(q(S))$. The minimum cut has capacity $1-D$. Return the position assigned by a maximum flow, and use the residual target law on the unmatched mass. Thus full information achieves $A=H=alpha$.

#pagebreak()
= 3. A partition problem for the minimax loss

For either model, optimize the protocol separately for each pair of laws. Define
$ R^A = sup_(V,p,q) (alpha(p,q)-max A), quad
  R^H = sup_(V,p,q) (alpha(p,q)-max H). $ <regrets>
The suprema range over finite alphabets with no uniform size bound. The inner maxima are over valid protocols. Our resource is the number of observable labels per proposal. We impose no bound on preprocessing or on the cost of implementing a protocol.

Let $Pi_m$ consist of partitions $pi=(0=x_0<=x_1<=dots<=x_m=1)$. Repeated knots are allowed. Write $I_pi F$ for the linear interpolant, ignoring zero-length cells. Define
$ B_pi (x)=(I_pi F)(max{x,x_1}), quad L_pi (x)=B_pi (x)-F(x). $ <profile>
The first cell is flat at height $F(x_1)$. The remaining cells are chords of $F$. The flat cell accounts for a label that cannot be returned directly. Unused labels correspond to zero-length cells.

#image("profiles.svg",width:100%)
#caption[*Figure 1.* Two proposals. (a) The power curve and the optimal fixed profile with interior knots $0.2, 0.6$. (b) The two loss functions from Section 6 and their pointwise average. Their peaks occur at different masses. The vertical scales differ.]

#thm[Theorem 1.][For all $k>=2$ and $m>=1$, let $lambda$ range over point masses on $Pi_m$ for a fixed encoder and all probability measures on $Pi_m$ for the shared model. In each case,
$ R^A = R^H = min_lambda max_(0<=x<=1) EE_(pi tilde.op lambda) L_pi (x). $ <main>
Write  $R_"fix"$ and $R_"pub"$ for the two values. For fixed $k$,
$ lim_(m->infinity) m^2 R_"fix" = (k-1)/(2k), quad
lim_(m->infinity) m^2 R_"pub" = (k-1)/(3k). $ <asym>]

The order of operations matters. The seed is drawn before the decision, but the adversarial mass $x$ tests the *average* profile. Sections 4 and 5 prove the finite formula, Section 6 treats small budgets, and Section 7 proves the limits. The equality of worst losses in @main can hide a gap on one input. For example, take $k=2$, $m=1$, $q=(1/2,1/2)$ and $p=(0,1)$. The selector must always output the second token. No direct return is possible, but replacements hit with probability $3/4$.

#pagebreak()
= 4. From a protocol to a partition and back

Fix a pair $(p,q)$. For a distribution $lambda$ on partitions define
$ B_lambda (x) = EE_(pi tilde.op lambda) B_pi (x), quad d_lambda = max_(S subset.eq V) {B_lambda (q(S))-p(S)}. $ <budget>
Call a token *excluded* if $q_i>0$ and $p_i=0$. Its presence forces at least one label to be unavailable for direct return. Such tokens will suffice to prove the minimax lower bound. We remove this condition for the general instance formula in Appendix A.

#thm[Theorem 2 (direct returns on a given input).][For every admissible $lambda$, there is a valid protocol with $1-A=d_lambda$. If the proposal law gives positive mass to an excluded token, the optimal value of $1-A$ is exactly $min_lambda d_lambda$, with the same choices of $lambda$ as in Theorem 1.]

== 4.1. Recovering a profile from the return probabilities

Condition on the public seed, if present. Write $Q_g=sum_i q_i R_(i g)$ for the probability of a label and drop zero-mass labels. Let $u_g$ be the probability of directly returning a position labeled $g$. Define its rate $c_g=u_g/Q_g$. The bound $c_g<=k$ follows because $u_g$ is at most the expected number of occurrences of $g$.

Even conditional on the entire label list, the token at a position labeled $g$ has law $q_i R_(i g)/Q_g$. Independence of the proposals and of their private coins gives this factorization. The selector has no further information about that token. Hence the direct mass at token $i$ and the probability of declining a direct return are
$ a_i=q_i sum_g R_(i g)c_g, quad d=1-sum_i a_i=1-sum_g u_g. $ <rates>
Only $EE a_i<=p_i$ is required after averaging over the seed. If $i$ is excluded, nonnegativity forces $a_i=0$ for almost every seed. Every label this token can emit has rate zero.

Sort the labels by increasing $c_g$. Concatenate intervals of lengths $Q_g$ and slopes $c_g$ to form a convex polygonal function $U$ starting at zero. Use the endpoints as $pi$, padding at 1 if needed. At a knot $x_j$ the event that all labels lie in the first $j$ cells has probability $F(x_j)$. Except for at most $d$ of that mass, a direct return must come from those cells. Thus $U(x_j)+d>=F(x_j)$. With an excluded token the first cell has slope zero. Interpolating then gives
$ U(x)+d>= B_pi (x) quad (0<=x<=1). $ <necessary>

For a set $S$ take length $sum_(i in S) q_i R_(i g)$ from each cell $g$. The total length is $q(S)$ and the integral of the slopes is $a(S)$. Taking the lowest slopes first minimizes this integral, so $U(q(S))<=a(S)$. Average @necessary over the seed to obtain $B_lambda (q(S))<=p(S)+1-A$ for the induced partition law. This proves necessity in Theorem 2.

#pagebreak()
= 4.2. Realizing the profile with exactly $m$ labels

We now construct a protocol for any $lambda$. We may suppose its support is finite. The vector of values $B_lambda (q(S))$ indexed by all subsets is in the convex hull of a compact set in finite dimensions. A finite mixture preserves these coordinates, including the value at zero, and hence preserves $d_lambda$. A point mass needs no reduction.

Imagine first that each proposal carries an independent uniform rank in $[0,1]$. We will couple the ranks to tokens in Section 4.3. A partition labels ranks by cell. Decline a direct return if all labels are in the first cell. Otherwise choose the highest occupied cell, breaking ties by the earliest position. For a noninitial cell $[l,r]$ of positive length, its winning probability is $F(r)-F(l)$, and the selected rank is uniform on the cell. Endpoints have probability zero. The cumulative mass of ranks returned directly is therefore $B_pi (x)-B_pi (0)$.

== Cutting the lower ranks

Average over partitions. Let $G(x)=B_lambda (x)-B_lambda (0)$ and $c=d_lambda-B_lambda (0)$. The empty set in @budget gives $c>=0$, and $d_lambda<=1$ gives $c<=G(1)$. Choose a common cutoff $z$ with $G(z)=c$. We want the cumulative mass
$ U_* (x)=(G(x)-c)_+=(B_lambda (x)-d_lambda)_+. $ <cutoff>
This function is convex and nondecreasing. It has total mass $1-d_lambda$ and satisfies $U_* (q(S))<=p(S)$ for every $S$. It remains to implement the cut without using an extra label.

In each partition, send the first label for every rank below $z$. In a noninitial cell $[l,r]$ put $b=max(l,z)$. Skip empty cells, including those with $b>=r$. Ranks in the surviving part still send the original label. As before, the highest occupied label wins. If that label is noninitial, its new winning probability is $F(r)-F(b)$. Return the winning position with probability
$ rho = (F(r)-F(l))/(r-l) dot (r-b)/(F(r)-F(b)). $ <thin>
Otherwise decline. The first label is always declined. Convexity makes the secant slope on $[b,r]$ at least that on $[l,r]$, so $0<rho<=1$. Conditional on winning this cell, the selected rank is uniform on $[b,r]$. The coin in @thin restores the original return density on this part of the cell.

#thm[Example.][For $k=2$, cutting $[0.2,0.6]$ down to $[0.4,0.6]$ raises the winning density from $0.8$ to $1$. Accepting with probability $0.8$ leaves direct mass $0.16$ on the surviving interval.]

For each partition this operation removes precisely the density below $z$. Averaging gives @cutoff. The selector uses only the labels, the chosen partition, and independent randomness. It never observes the rank.

#pagebreak()
= 4.3. Coupling uniform ranks to the proposals

The rank of a proposal must be uniform marginally, yet ranks that are likely to win should be assigned to tokens with enough target mass. The following elementary allocation argument lets us do this with the same coupling for every seed.

#thm[Lemma 3 (allocation by rank).][Let $U$ be a nondecreasing convex polygonal function on $[0,1]$ with $U(0)=0$ and slope function $u$. There exist nonnegative measures $M_i$ on $[0,1]$ satisfying
$ sum_i M_i=d x, quad M_i ([0,1])=q_i, quad a_i:=integral u(x) thin d M_i (x)<=p_i $ <allocation>
if and only if $U(q(S))<=p(S)$ for all $S subset.eq V$. Here $d x$ is Lebesgue measure.]

#proof Necessity follows by taking the smallest slopes first. For sufficiency, omit zero-proposal tokens and order the rest by increasing $r_i=p_i/q_i$. Initially give each row a consecutive interval of length $q_i$, in order. For every prefix the total integral is at most its target mass.

Process the rows from left to right. If $a_j>p_j$, some earlier row $i$ has slack. The prefix ending at $j$ has kept its initial total because all exchanges made so far were internal to that prefix. Put $mu_i=a_i/q_i$ and $mu_j=a_j/q_j$. Then
$ mu_i<r_i<=r_j<mu_j, quad
 f=min(p_i-a_i,a_j-p_j), quad w=f/(mu_j-mu_i). $ <swap>
Exchange mass $w$ between these two rows, taking the same fraction of each part *within* a row. More precisely, subtract $(w/q_i)M_i$ from row $i$ and $(w/q_j)M_j$ from row $j$, then add each piece to the opposite row. The inequalities in @swap imply $w<=min(q_i,q_j)$. This preserves row masses and the sum of the measures, increases $a_i$ by $f$, and decreases $a_j$ by $f$.

Each exchange fills an earlier row or removes the current excess. Thus finitely many exchanges suffice. All rows are represented on a common finite refinement of the original row intervals and the knots of $U$. #h(1fr)#done

== Finishing the construction

Apply Lemma 3 to $U_*$. On observing token $i$ with $q_i>0$, draw a private rank from $M_i/q_i$ independently at each occurrence. Report the resulting label under the selected partition and cutoff. The ranks are independent uniforms. Conditional on a rank, the probability of direct selection depends on the rank and seed but has no further dependence on token identity. Averaged over the seed, its contribution per unit of rank is $U'_*$. Hence @allocation gives exactly the direct mass at each token.

If $d_lambda>0$, draw every replacement from the common law $(p_i-a_i)/d_lambda$. If it is zero, all target constraints already hold with equality. This proves Theorem 2.

#pagebreak()
= 5. From individual inputs to the worst case

For a partition law let $e_lambda=max_x (B_lambda (x)-F(x))$. Theorem 2 gives $1-A=d_lambda<=D+e_lambda$. Since $H>=A$, this proves both upper bounds in @main.

== 5.1. A single family of hard inputs

Use $n>=2$ equally likely proposal tokens. Start with target masses $(i/n)^k-((i-1)/n)^k$, $i=1,...,n$, and transfer the mass of the first token to the last. The first token is now excluded. With full information we can take the largest index, replacing it by the last token when the list consists entirely of ones. This gives the target and $D=n^(-k)$, since the all-ones list cannot yield a hit.

Every prefix of length $i$ has target mass at most $F(i/n)$. For any protocol, the necessity argument of Section 4.1 induces an admissible $lambda$ and yields
$ 1-A >= max_(0<=i<=n) EE_lambda L_pi (i/n) >= e_lambda-k/n. $ <discrete>
Both $B_pi$ and $F$ have slopes in $[0,k]$, so their difference is $k$-Lipschitz. This proves the last inequality. The input did not depend on the encoder, even though the encoder can inspect both probability tables.

== 5.2. Bounding hits on replacement

Fix the seed and all the labels. At a position labeled $g$, even the best guess has conditional probability at most $max_i q_i R_(i g)/Q_g$ of matching the hidden token. This bound holds for any replacement rule, including one chosen as a function of the labels. Multiply by $Q_g$ and sum over labels and positions. A union bound gives
$ H-A <= k EE [sum_g max_i q_i R_(i g)] <= k m max_i q_i. $ <guess>
Consequently $alpha-H >= min_lambda e_lambda - (k+k m)/n - n^(-k)$ on this family. Hold $m,k$ fixed and send $n$ to infinity. This completes the proof of @main. The optimization of $H$ may use a different protocol from that of $A$.

*Strictly positive tables.* The same suprema hold if both laws must have full support. At each fixed $n$, mix the target above with a vanishing amount of uniform mass. The set of triples consisting of output law, direct probability and hit probability is compact. For a single rule this follows from the finite products of simplexes defining the protocol, and for shared rules one takes the compact convex hull. Any limit point of optimizing triples remains feasible at the original target. The optimal probabilities are thus upper semicontinuous in the target, while @cut is continuous. The loss can be approximated from below before increasing $n$.

#pagebreak()
= 6. What changes at small label budgets?

== 6.1. A fair coin on one particular input

We prove the claim following Table 1. Split each of the five classes into any common number of equiprobable tokens and divide its target mass equally. Assume a fixed encoder with at most three labels has $d=1-A<=1/250$. Use the sorted rates and $U$ from Section 4.1. There are no excluded tokens here. The knot inequalities $U(x_j)>=x_j^2-d$ and the subset bound $U(q(S))<=a(S)$ still hold.

The smallest rate is at most $0.3$ since class 1 has proposal mass $1/5$ and target mass $3/50$. The largest rate is at least $1.7-5d$ since class 5 has direct mass at least $17/50-d$. Merge equal rates. There must be at least two segments. Write $a$ for the end of the first and $b$ for the start of the last. The inequalities $a^2-d<=0.3a$ and $(1.7-5d)(1-b)<=1-b^2$ give
$ a<=0.3+10d/3, quad b>=0.7-5d. $
The last segment can win only if at least one label lies in it. This explains the second inequality. We have $a<0.4<b$. With at most three segments, $U$ is linear between $a$ and $b$. Interpolating the knot bounds yields
$ U(0.4)>=0.16+(0.4-a)(b-0.4)-d>=0.19-2.5d+50d^2/3>0.18. $
Yet the first two classes have total proposal mass $0.4$ and total target mass $9/50=0.18$, a contradiction. Thus $A<0.996$. With 400 tokens per class, @guess adds at most $6/2000$, so $H<0.999$. The public coin still gives $A=H=1$ and a uniform law within each class. Splitting the classes is needed here to bound accidental hits.

== 6.2. Two labels give no minimax improvement

For $m=2$ there is one interior knot $b$. Even for a random $b$, a single knot $b_0=(EE b^k)^(1/k)$ does at least as well pointwise. For $x<=b_0$, $EE B_pi (x)>=EE b^k=b_0^k$. For $x>=b_0$, the extension of the last chord lies below the profile, giving
$ EE B_pi (x)>=1-(1-x)sum_(j=0)^(k-1) EE b^j >= 1-(1-x)sum_(j=0)^(k-1)b_0^j. $
The second inequality follows from the power mean inequality, and the last expression is the profile of the deterministic knot $b_0$. The inequality for $b=1$ follows by continuity. Thus for any $k$, the two-label minimax values coincide.

#pagebreak()
= 6.3. A strict minimax improvement with three labels

For $k=2$, the maximum loss on the first cell is $x_1^2$. On every subsequent cell it is one quarter of the squared length. If the maximum loss is $e$, the total length is at most $(2m-1)sqrt(e)$. All these length bounds can be attained simultaneously. Therefore
$ R_"fix"=1/(2m-1)^2 quad (k=2). $ <two>
For $m=3$ this gives $1/25$, using the interior knots $0.2$ and $0.6$.

Consider an equal mixture of the partitions with interior knot pairs $(0.14,0.525)$ and $(0.24,0.685)$. On each cell of the common refinement, the average loss is a quadratic $a x+b-x^2$. Testing the endpoints and any interior vertex gives the following exact values.

#tbl((1.15fr,1fr,1fr,1.05fr),hd[Cell],hd[$a$],hd[$b$],hd[Maximum loss],
  [0 to 0.14],[0],[0.0386],[0.0386],
  [0.14 to 0.24],[0.3325],[$-0.00795$],[0.0196890625],
  [0.24 to 0.525],[0.795],[$-0.11895$],[0.03905625],
  [0.525 to 0.685],[1.225],[$-0.3447$],[0.03045625],
  [0.685 to 1],[1.605],[$-0.605$],[0.03900625])
#caption[*Table 2.* Coefficients and cell maxima for the mean of the two loss curves in Figure 1(b).]

#thm[Corollary 4.][For two independent proposals and three labels,
$ R_"pub" <= 6249/160000 < 1/25 = R_"fix". $ <strict>
This certificate concerns a fair coin. Section 6.5 obtains the strictly smaller optimum over arbitrary lotteries.]

== 6.4. Approximating the finite game

The map $(pi,x) mapsto B_pi (x)$ is continuous, including at repeated knots. To see this, move each knot by at most $epsilon$ while preserving order. The point with the same relative position on a corresponding cell moves by at most $epsilon$ and its height by at most $k epsilon$. Returning to the original coordinate costs at most another $k epsilon$. This argument includes a collapsed cell and the initial flat part. Compactness of the partition simplex and weak compactness of probability measures on it now give attainment in @main. The averaged profiles converge uniformly under weak convergence by equicontinuity.

Restricting knots and test points to multiples of $1/N$ changes the value by at most $3k/N$. The first restriction costs at most $2k/N$ by the preceding argument, and the second costs at most $k/N$ by the Lipschitz bound. The shared problem on the finite mesh is a linear program in the probabilities of the partitions and a common upper bound on the loss. Its size can be large.

#pagebreak()
#set math.equation(numbering:none)
= 6.5. The exact optimum for three labels

The two rules in Table 2 already beat the best fixed encoder. Can an arbitrary lottery do better? The answer comes from making the mean loss constant on a whole interval. We use $r$ for a knot parameter to avoid confusion with the probability $A$ of direct return.

#thm[Theorem 4A (three labels).][For $k=2$ and $m=3$, set
$ r=3/(2+4 sqrt(3)), quad l=1/4+(5r)/12, quad h=3/4+r/6. $
The shared minimax loss is
$ R_"pub"=V_*:=r^2/3=(1-h)^2 approx 0.03763510394. $
In the partition game the unique optimal law takes its first knot $a$ uniformly on $[0,r]$ and its second knot at $b(a)=l+(2a-a^2)/(4r)$.]

== Constructing a flat maximum

Write $E_(a,b)(x)$ for the loss with knots $0<=a<=b<=1$. On the three cells the losses are $a^2-x^2$, $(x-a)(b-x)$ and $(x-b)(1-x)$. Equivalently,
$ E_(a,b)(x)=a^2-x^2+(a+b)(x-a)_+ +(1-a)(x-b)_+. $
The second change of slope is $1-a$. To cancel the curvature of $-x^2$ over a range of second knots we want $(1-a) (d a)/r=2 thin d b$. This gives the stated map, with $b(0)=l$, $b(r)=h$ and $1/3<r<l<h<1$.

Let $E(x)$ be the resulting mean. For $x>=h$, use $EE b(a)=2h-1$ to obtain $E(x)=V_*-(x-h)^2$. In $(l,h)$ the second change of slope contributes exactly $2$ per unit length, so $E''=0$. There is no atom at either endpoint. Matching value and derivative at $h$ gives $E(x)=V_*$ on $[l,h]$. Between $r$ and $l$ the second derivative is $-2$, so $E(x)=V_*-(x-l)^2$.

It remains to control the first knots. For $0<=x<=r$, only the first positive part contributes. Integrating $(a+b(a))(x-a)/r$ from $0$ to $x$ gives
$ E(x)-V_* = x^2/(48r^2) (24r l-48r^2+(8r+4)x-x^2). $
Replacing $x$ by $r$ in the positive linear term and dropping $-x^2$ bounds the bracket by $2r(5-15r)<0$. Hence the maximum is attained precisely at zero and on $[l,h]$. This proves the upper bound.

#pagebreak()
= 6.6. A matching adversarial distribution

To prove optimality we put weight only where the proposed lottery suffers its maximum loss. The test must penalize every fixed pair of knots, including choices that place the first knot inside the interval of second knots.

Write $t$ for the inverse of $b(a)$ on $[l,h]$. Give the point zero unit mass. Add a measure $mu$ on $[l,h]$ with
$ mu([l,x])=(4r)/(1-t(x)) quad (l<=x<h), quad
  mu({h})=(2r)/(1-h)-(4r)/(1-r). $
The mass at $h$ is positive because $2h>1+r$. The total mass including zero is $M=1+2r/(1-h)$. For $l<=b<=h$,
$ J(b):=integral (b-x)_+ thin d mu(x)
     =integral_l^b (4r)/(1-t(x)) thin d x=2t(b). $
The last equality follows from $b'(a)=(1-a)/(2r)$. In particular,
$ integral (1-x) thin d mu(x)= J(h)+(1-h) mu([l,h])=4r. $

== Completing a square

For any fixed pair $a<=b$ and $x in [l,h]$,
$ E_(a,b)(x) >= (x-b)(1-x)+(1-a)(b-x)_+. $
For $x>=a$ the two sides coincide. For $x<a$ the right side is $(x-a)(b-x)<=0$. If $b$ lies outside $[l,h]$, the same lower bound holds with $b$ on the right clipped to that interval. Below $l$ the last-cell loss decreases when $b$ increases to $l$. Above $h$, for $x>=a$ the middle-cell loss decreases when $b$ decreases to $h$, and for $x<a$ the clipped expression remains nonpositive.

Let $v$ denote the clipped value, $u=t(v)$ and $K=integral (x-l)(1-x) thin d mu(x)$. Including the test at zero, every pair has unnormalized cost at least
$ a^2+K-4r(v-l)+2u(1-a)=K+(a-u)^2. $
The proposed pairs have $u=a$ and attain equality. Averaging over the proposed lottery in the opposite order gives $K=M V_*$ because its loss equals $V_*$ everywhere on the test support. Thus the normalized test forces cost at least $V_*$ for every lottery. Bounded continuous payoffs justify both orders of integration. This proves the value in Theorem 4A.

#pagebreak()
= 6.7. How many public choices are needed?

== Uniqueness in the partition game

An optimal law must have equality in the preceding bound almost surely. If $b<l$, clipping improves the lower estimate strictly at $l$. If $b>h$, equality would require $a=r<l$ and clipping is then strict at $h$. Thus the law is supported on the graph of $b(a)$. Its continuous mean loss equals $V_*$ on $[l,h]$ since the adversarial measure charges every open subinterval.

On $(l,h)$ the first knots contribute no slope changes. The increase of the right derivative of the mean profile from $u$ to $v$ is therefore
$ integral_(u<b(a)<=v) (1-a) thin d lambda(a) = 2(v-u) quad (l<u<v<h), $
where $lambda$ is the first-knot law. Here the profile is the loss plus $x^2$. Changing variables by $b'(a)=(1-a)/(2r)$ forces $d lambda=(d a)/r$ on $(0,r)$. This already has unit mass. Theorem 4A concerns the partition law. Many different token implementations can realize it. #h(1fr)#done

#thm[Corollary 4B (finite public support).][Let $R_s$ denote the minimax loss for two proposals and three labels when the seed has at most $s>=1$ values with arbitrary probabilities. Then
$ (8r^2 (h-l)^3)/(12M (2s+1)^2) <= R_s-V_* <= r/(16s^2). $]

#proof The proof of @main preserves the support restriction in both directions. The optimization is compact by parametrizing $s$ partitions and their weights. An average profile with $s$ pairs of knots has at most $2s+1$ affine pieces on $[l,h]$. Write $W$ for the maximum mean loss. On a piece of length $d$, the integral of $W$ minus the mean loss is at least $d^3/12$. The gap is a quadratic of leading coefficient one and is nonnegative at the midpoint. The test density there is $8r^2/(M(1-t(x))^3) >= 8r^2/M$. Integrate the gap against the test, then use $sum d^3 >= (h-l)^3/(2s+1)^2$ and the test lower bound on the mean loss.

For the upper bound replace the uniform first knot by the midpoints of $s$ equal intervals. For fixed $x$, $E_(a,b(a))(x)+3a^2/(4r)$ is convex in $a$. On the middle branch the second derivative before correction is $-2b'(a)+(x-a)b''(a)>=-3/(2r)$. The outer branches are convex, and both derivative jumps are upward by the positive-part formula. Jensen's inequality on each interval costs at most $3/(4r)$ times its variance $r^2/(12s^2)$. This proves the claim. #h(1fr)#done

#pagebreak()
= 6.8. The threshold for any number of proposals

#thm[Theorem 4C.][For every integer $k>=2$, sharing randomness strictly improves the minimax loss if and only if $m>=3$. Two seed values suffice for strict improvement. Their probabilities may depend on $k$ and $m$.]

One label allows only one partition, and Section 6.2 settles two labels. We first explain how to compare three cells. We then extend the improvement to every larger budget.

== Equal errors for a fixed rule

Use $F(x)=x^k$ on the positive half-line. Work at maximum error one before rescaling. The first cell ends at 1. Given a left endpoint, place the next right endpoint so the peak chord error is one. Strict convexity makes this error strictly increasing and continuous in the right endpoint, from zero to infinity. Moving a left endpoint to the right strictly reduces the error for fixed right endpoint. This follows by comparing the two chords on the smaller interval. Thus the construction reaches as far as possible at each step. On ending at $c_m$, rescaling to $[0,1]$ gives fixed minimax loss $c_m^(-k)$ by homogeneity.

Write the first three cells as $[0,1],[1,b],[b,c]$, with peaks at $0,y,z$. Their heights are all one. For small $epsilon>0$, mix two rules on $[0,c]$. Give weight $epsilon$ to the pair $(y,z)$, whose loss vanishes at both interior peaks. Give the remaining weight to
$ (1- epsilon (U-99)/(100k), quad b(1-(2 epsilon)/(5k))). $
Take the bound $U>=100 y^k$ from Section 6.9. The decrease of the first knot pays for the larger flat-cell loss of the rare rule. The decrease of the second knot redistributes the remaining cost.

== The three first variations

For a chord on $[a,b]$ with slope $s$ and interior peak $w$, the partial derivatives of its height at fixed $w$ with respect to the left and right knots are
$ -(s-F'(a))(b-w)/(b-a), quad (F'(b)-s)(w-a)/(b-a). $
Call these $-P,Q$ on $[1,b]$ and call the left derivative on $[b,c]$ $-C$. Differentiating under a common scaling gives $b Q-P=k$, since the derivative in the peak coordinate vanishes. Put $alpha_0=P/k$. The right derivatives of the mean loss at $epsilon=0$ at the three old peaks are, respectively,
$ y^k-1-(U-99)/100, quad alpha_0 (U-139)/100-7/5, quad -1+(2b C)/(5k). $

#pagebreak()
= 6.9. All three peaks decrease

The peak equation on $[1,b]$ is $1+k y^(k-1)(y-1)-y^k=1$, hence $y=k/(k-1)$. The peak lies at or to the right of the midpoint of each chord because $F'$ is convex and its average is the chord slope. Therefore
$ alpha_0 <= (y^(k-1)-1)/2. $
Put $n=k-1$. Use the following bounds.

#tbl((1fr,1fr,1fr,1fr),hd[$n$],hd[Bound on $y^n$],hd[$U$],hd[Bound on $alpha_0$],
  [1],[2],[400],[0.5],
  [2 to 3],[2.38],[338],[0.69],
  [4 to 5],[2.50],[306],[0.75],
  [6 and above],[2.75],[295],[0.875])
#caption[*Bounds for Theorem 4C.* The sequence $(1+1/n)^n$ increases to $e<2.75$ and $(1+1/n)^(n+1)$ decreases to $e$. Evaluating the appropriate endpoints gives $100y^k<=U$ in every row.]

At zero, the first variation is at most $-1/100$. At $y$ it is negative by substitution of the two bounds in each row.

For the last derivative put $B=b^k$ and $w=b(z^(k-1)-b^(k-1))$. The midpoint loss on $[1,b]$ is at least $(sqrt(B)-1)^2/4$ by convexity of $x^(k/2)$. Hence $B<=9$. The height equation on $[b,c]$ gives, with $v=w/B$,
$ 1/B=(k-1)(1+v)^(k/(k-1))-k(1+v)+1 >= v^2/(2+v). $
Both expressions in the inequality vanish with their first derivatives at zero. The second derivative of the left side is at least $1/(1+v)$, which dominates $8/(2+v)^3$ for $v>=0$. Consequently $w^2<=w+2B<=w+18$ and $w<5$. Since $b C/k<=w/2$ by the midpoint property, the last derivative is negative.

The first-order expansions are uniform on small closed neighborhoods of the three peaks. The moving knots stay outside those neighborhoods and the fixed rare profile is continuous. Elsewhere the old loss has a uniform gap below one by compactness. A sufficiently small positive $epsilon$ therefore improves the maximum strictly.

To add one cell, start with the longer interval of the fixed construction. On $[0,c_(m+1)]$ dilate the improved $m$-cell prefix from $c_m$ to $c_m+delta$. It still has loss below one for small $delta>0$. The appended chord now has strictly smaller error than one. Induction and rescaling prove Theorem 4C. #h(1fr)#done


#pagebreak()
= 6.10. Independent certificates with rational data

#image("saddle.svg",width:98%)
#caption[*Figure 2.* Loss for two proposals and three labels. The fixed optimum has three isolated maxima. The optimal mean reaches its maximum at zero and throughout $[l,h]$. A finite lottery can approximate this plateau but cannot reproduce it exactly.]

We give a second way to check the value in Theorem 4A. It avoids numerical integration and bounds the game on the entire unit interval. Take a rational approximation to $r$ and define $l,h,b$ as before. On a mesh $t_i=i r/N$, put $b_i=b(t_i)$. Use the points $(b_i,2 t_i)$ as knots of a piecewise linear function $J_N$ that is zero to the left of $l$. The slopes increase. Put a mass at each $b_i$ for $i<N$ equal to the slope increase there. Choose the mass at $h$ so the first moment $integral (1-x) thin d mu_N=4r$. Check nonnegativity exactly. Together with unit mass at zero, this gives a finite test.

With $K_N=integral (x-l)(1-x) thin d mu_N$, the hinge bound in Section 6.6 gives, after clipping the second knot to $v$,
$ K_N+a^2-4r(v-l)+(1-a)J_N (v). $
At $v=b_i$ this equals $K_N+(a-t_i)^2$. Between adjacent knots it is affine in $v$. Thus the lower bound $K_N/(1+mu_N ([l,h]))$ applies to all partitions, including ones with arbitrary real knots.

For the upper bound, average the $N$ pairs at the midpoints of the $t$-mesh. On each interval between consecutive knots of the combined profile, the loss is a quadratic. Check its endpoints and any interior vertex. With $N=2048$, outward rounding gives
$ 0.03763510293956 <= R_"pub" <= 0.03763510709229. $

A smaller pair of rational certificates in Lean uses nine positive test points plus zero, and an equal mixture of 32 partitions. After clearing denominators the checked inequalities give lower and upper bounds of $4025/107136$ and $31582180157/838860800000$ for the rational partition game. Uniform continuity and approximation of probability laws by finite rational mixtures give the same bounds for real knots. These certificates are separate from the finer bounds above.

The script #raw("checks/saddle.py") verifies the $N=2048$ bounds. The 32-rule channel is also tested by exact enumeration on seven small inputs with 8,388 paths. A separate check in #raw("checks/threshold.py") certifies strict improvement for $m=3$ at 15 values of $k$ from 2 through 64. The proof in Section 6.9 needs a sufficiently small perturbation. For example, at $k=2$, taking $epsilon=1/200$ in that particular construction already makes the loss at zero too large.

#pagebreak()
#set math.equation(numbering:"(1)")
= 7. The leading constants

We prove @asym for fixed $k$ as $m$ grows. The calculation isolates the effect of sharing a random seed. A fixed partition incurs the largest interpolation error on a cell. With a random shift, every fixed test point sees an average over its possible positions in a cell.

== 7.1. A change of variable

Use the integral of the square root of the second derivative as a coordinate. For $F(x)=x^k$ the normalized coordinate and its scale are given by
$ L=integral_0^1 sqrt(F''(t)) thin d t = 2 sqrt((k-1)/k), quad
  y(x)=1/L integral_0^x sqrt(F''(t)) thin d t=x^(k/2). $ <change>
On a cell $[a,b]$ let $l$ and $u$ denote the minimum and maximum of $F''$ there. Subtract a quadratic of second derivative $l$ or $u$ and use convexity or concavity. For the ordinary chord error $J_pi=I_pi F-F$ this gives
$ l/2 (x-a)(b-x) <= J_pi (x) <= u/2 (x-a)(b-x). $ <chords>
In particular $L_pi >= J_pi$ everywhere, including on the flat first cell.

== 7.2. Lower bounds

For a fixed partition use $max_x J_pi (x)$. For a lottery on partitions we have
$ max_x EE_lambda L_pi (x) >= EE_lambda integral_0^1 J_pi (x) thin d y(x)
  >= min_(pi in Pi_m) integral_0^1 J_pi (x) thin d y(x). $ <integral>
This step tests a common measure against every partition. It requires no exchange of a minimum and a maximum.

Fix $eta in (0,1)$ and restrict to $[eta,1]$, shortening any chord crossing $eta$. This only decreases the error on the retained interval. For either single-partition objective above, the largest retained cell in a minimizing sequence tends to zero. Indeed, a uniform mesh gives vanishing error, whereas a cell of length bounded below would have positive cost by @chords. On the retained cells, $u/l$ therefore tends to 1 uniformly.

Write $Delta y=y(b)-y(a)$. At the midpoint of each retained cell the error is at least $(1-o(1)) L^2 (Delta y)^2/8$. Some cell has $Delta y >= (1-y(eta))/m$. For the integral we instead have
$ integral_a^b J_pi (x) thin d y(x) >= (l^(3/2))/(12L) (b-a)^3
 >= (1-o(1)) L^2/12 (Delta y)^3. $
Here $integral_a^b (x-a)(b-x) thin d x=(b-a)^3/6$. Summing and using $sum (Delta y)^3 >= (1-y(eta))^3/m^2$, then letting $eta$ decrease to zero after $m$ tends to infinity, gives lower bounds $L^2/8$ and $L^2/12$ for the two scaled losses.

#pagebreak()
= 7.3. Matching constructions

For $k>2$, the second derivative of $F$ vanishes at zero. Relative estimates on $F''$ near this endpoint would therefore require care. We spend a vanishing fraction of the cells there and use the same endpoint construction in both models.

== Controlling the first cells

For sufficiently large $m$, set $a_m=m^(-1/2)$ and $r_m=ceil(m^(2/3))$. Divide $0<=y<=a_m$ into $r_m$ equal cells. The first is flat. Its maximum loss is $F(x_1)=y(x_1)^2$. On any ordinary cell $[a,b]$ the loss is at most $C_k (Delta y)^2$ for a constant depending only on $k$. To see this, put $t=a/b$ for $b>0$ and rescale the right endpoint to 1. The error and $(Delta y)^2$ both acquire a factor $b^k$. For $t<=1/2$ the remaining denominator $(1-t^(k/2))^2$ stays away from zero. For $t>1/2$, use @chords and $1-t^(k/2)>=1-t$. Thus the loss on the initial region is uniformly $o(m^(-2))$.

On $y>=a_m$, use cells of length $O(1/m)$ in the $y$ coordinate. The ratio of the endpoint coordinates on each cell is $1+O(m^(-1/2))$. The ratio of the largest and smallest values of $F''$ on a cell is consequently $1+o(1)$ uniformly. For $y=y(x)$ between $v=y(a)$ and $w=y(b)$, @chords now gives
$ L_pi (x) <= (1+o(1)) L^2/2 (y-v)(w-y). $ <pointwise>

== Fixed and randomly shifted partitions

For a fixed encoder, divide the remaining interval into $m-r_m$ equal parts in $y$. The spacing is $(1+o(1))/m$. The product of the two distances in @pointwise is at most one quarter of the squared spacing, giving the constant $L^2/8$.

For the shared model use a lattice of spacing $s_m=(1-a_m)/(m-r_m-1)$ in $y$. Translate it by a uniform offset on one spacing and clip at both endpoints of the remaining interval. This uses at most $m-r_m$ further cells. At each fixed point the distances to the untruncated lattice have the law of $(T,s_m-T)$ with $T$ uniform on $[0,s_m]$. Clipping can only shorten them. Thus
$ EE[T(s_m-T)]=s_m^2/6, quad max_x EE_lambda L_pi (x) <= (1+o(1)) L^2/(12m^2). $

Combining these bounds with Section 7.2 proves @asym. The passage from a random mesh to an exact output distribution uses the common allocation in Section 4. A random shift alone need not give the required marginal. #h(1fr)#done

#pagebreak()
= 8. Relation to earlier results

== Selection from multiple proposals

Hu et al. [1] analyze the optimal acceptance probability and distinguish independent sampling, successive sampling, and conditional Poisson sampling. Khisti et al. [2] give a canonical decomposition of multi-draft verification. Thomas and Pal [3] use convex minimization to approximate the full transport problem. We use their full-information setting as a benchmark and impose a separate restriction on what the selector observes. An error tolerance in an optimization procedure and a limit on the number of labels constrain different resources.

The public research prototype [4] develops selective replacement, grouping with independent randomized marks, recovery of the original token, and a correction for selection within a block. Appendix C uses its projection for successive sampling. The independent-draw results in Sections 3–7 use the cut formula and the rank construction and do not require the prototype's block sampler.

== Quantization and allocation

Doroshenko et al. [5, Lemma 4.1] construct conservative piecewise linear approximations to hockey-stick curves on prescribed supports. Kartowsky and Tal [6, Theorem 13] obtain a neighboring-posterior structure for binary channel upgrading under a mutual-information objective. Second-order approximation by chords and tangents is classical [7]. In the present problem the marginal constraint forces a flat initial cell on certain inputs, and every other cell must correspond to a feasible direct return. The first cell matters at finite budgets, as @two illustrates.

The welfare loss of auctions with severely bounded communication already has an inverse-square rate. With two uniform bidders and symmetric thresholds, Blumrosen, Nisan and Segal [8, §5, footnote 20] give the loss $1/(6m^2)$. The uniform-score integral in @integral for $k=2$ is the same quantity. Torabi and Walsh [9, Eq. (32)] use the gap between the maximum score and the selected score as a distortion measure. Quantile majorization and averaging over ranked intervals have close precedents in allocation theory [10, Theorem 3] and reduced-form auctions [11, Theorem 5].

Welfare for a fixed distribution averages errors against a given score law. Our test in Section 6.6 is itself optimized against the partition lottery. The additional constraint here is simultaneous feasibility for every token of a prescribed output law. Our proof obtains a partition from any admissible encoder, constructs a common allocation for a lottery of partitions, and controls matches generated by replacement. These steps link the approximation game to hit probability, beyond the score objective alone.

== Shared randomness

Shared randomness can also improve unbiased scalar estimation [12]. List-level coupling [13] studies coordination using randomness involved in generating the list. Here the public seed is independent of the list. Both sides may know the probability tables, and the selector has no access to the private random bits used to encode individual occurrences.

#pagebreak()
= 9. Scope and limitations

== 9.1. Position-specific encoders can perform better

Consider two independent proposals, two labels and three tokens $a,b,c$ with $q=1/4 (1,2,1)$ and $p=1/2 (0,1,1)$. For a single common encoder every label emitted by $a$ must be unavailable for direct return. At most one usable label remains. If its proposal probability is $x>0$, the probability that it occurs is $2x-x^2$. Conditional on this label, the share of $c$ is at most $1/(4x)$. The unconditional direct mass of $b$ is at most $1/2$. Consequently
$ A <= min(2x-x^2,1-x/4) <= (23+sqrt(17))/32 approx 0.8476. $ <bit>
At $x=0$ the direct probability is zero. The two bounds in the minimum meet at $x=(9-sqrt(17))/8$. To attain them, let $c$ always send 1, let $b$ send 1 with probability $2x-1/2$, and let $a$ send 0. Choose the first 1 if present and otherwise generate $c$.

Now let the first position send 1 on $b$ and $c$. At the second position send 1 on $c$ and with probability one half on $b$. Send 0 otherwise. Prefer a 1 in the second position, then a 1 in the first, and generate $c$ if both labels are zero. The direct masses are $(0,1/2,3/8)$ and the remaining $1/8$ goes to $c$. Direct return thus has probability $7/8$, strictly above @bit.

Split each token into 100 equally weighted copies, keeping the same ratios. The common-encoder bound still applies by summing masses within each class. By @guess the probability of an additional hit is at most $4/200=0.02$. The position-specific rule, with replacement uniform over the copies of $c$, still achieves at least $7/8$ actual hits. This example compares position-specific encoders to a single fixed common encoder.

== 9.2. What the constants measure

The ratio of the two leading terms in @asym is $2/3$. It describes a reduction in the worst loss relative to full information at a fixed label budget. The bound gives neither a proportional increase in hits on a given input nor a prediction of generation speed.

The protocols may require sorting, a distribution over many partitions, or a large allocation matrix. Enumerating lists or partitions may be prohibitive. A faster verifier would have to offset these costs with work saved on accepted continuations. The theory concerns one selection step. Applying it to a sequence requires the appropriate conditional law at each realized history. Appendices E and F report CPU and GPU tests with small models.

#pagebreak()
= Appendix A. Direct returns on arbitrary inputs

The flat first cell in Theorem 2 is compulsory when an excluded token is present. When every proposal token has positive target probability, it can be useful to allow direct returns from the first cell. For instance, one label suffices if $p=q$. This appendix gives an exact characterization for all pairs $(p,q)$.

For $pi in Pi_m$ and $0<=d<=1$, let $W_(pi,d)$ interpolate the values $(F(x_j)-d)_+$ at the knots of $pi$. The truncation takes place at the knots before interpolation. Let $nu$ be a joint law on $(pi,d)$, restricted to a point mass in the fixed model.

#thm[Proposition 5.][For either model, the optimal direct-return deficit is
$ 1-max A = min_nu EE_nu d, quad
  EE_nu W_(pi,d) (q(S))<=p(S) quad (S subset.eq V), $ <allinputs>
where the inequalities specify the constraints on the minimization.]

#proof Given a protocol, use the slopes from Section 4.1 for each seed. At every knot, $U(x_j)>=F(x_j)-d$ and $U(x_j)>=0$. Linear interpolation gives $U>=W_(pi,d)$ without requiring a zero slope. Since $U(q(S))<=a(S)$, averaging proves the constraints.

Conversely, for a given $(pi,d)$ label a uniform rank by its cell. Select the highest occupied cell, breaking ties by first occurrence. When this cell is $[a,b]$ with $a<b$, return its winning position with probability
$ ((F(b)-d)_+ -(F(a)-d)_+)/(F(b)-F(a)). $ <thinningA>
The numerator lies between zero and the denominator. The return rank is uniform within the winning cell conditional on direct return, so the cumulative direct mass equals $W_(pi,d)$. Every such function is convex and nondecreasing. Its value at 1 is $1-d$.

As in Section 4.2, the average of the finite vector of constraint coordinates and the objective can be realized by a finite mixture. Compactness gives a minimum. Apply Lemma 3 to the average cumulative function and draw all replacements from the residual target law. The resulting protocol has the stipulated deficit. #h(1fr)#done

The constraints in @allinputs and the maximum in @budget can be checked on prefixes ordered by increasing $p_i/q_i$ among positive proposal masses, including the empty prefix. Indeed, at fixed proposal mass the cheapest fractional subset fills the lowest ratios first. Its cost is linear between consecutive prefix masses. Subtracting this cost from a convex profile gives a convex function on each such interval, with a maximum at an endpoint. Tokens of zero proposal mass can be omitted from the subsets and retained in the replacement law.

#pagebreak()
= Appendix B. A dual check using scores

The shared model admits another route to the asymptotic lower bound. It also identifies which part of the argument agrees with quantized welfare maximization. Without public mixing, the attainable vectors need not form a convex set.

== B.1. The marginal constraint gives signed scores

Fix $q$. Let $cal(A)_m$ be the set of direct-return vectors before imposing $a<=p$, allowing the selector to decline. It is the compact convex hull of vectors obtained with a single common encoder. The condition $a<=p$ is necessary and sufficient for completing the marginal with replacements. Define $h_m (v)=max_(a in cal(A)_m) v dot a$. Then
$ 1-max_(a in cal(A)_m, a<=p) sum_i a_i
   = sup_(v<=bold(1)) {p dot v - h_m (v)}. $ <scoredual>

For a direct proof introduce multipliers $0<=lambda_i<=T$. The maximum over $a in cal(A)_m$ of $sum_i a_i - T sum_i (a_i-p_i)_+$ equals
$ min_(0<=lambda<=T){lambda dot p + h_m (bold(1)-lambda)} $
by the finite-dimensional minimax theorem for continuous bilinear payoffs on compact convex sets, applied to the affine Lagrangian. The zero vector is feasible. Thus any limit point of maximizers as $T$ grows must satisfy $a<=p$, since otherwise the penalty would diverge. Compactness gives convergence to the constrained value. Substitute $v=bold(1)-lambda$ to obtain @scoredual. All vector inequalities are componentwise.

For full information the same argument gives $h_infinity (v)=EE max(0,v_(X_1),...,v_(X_k))$. Subtracting the two dual optima bounds the loss in direct returns above by $sup_(v<=bold(1))(h_infinity (v)-h_m (v))$. The dual permits negative scores. Setting them to zero without adjusting the encoder can invalidate this bound because a label can mix positive and negative tokens.

== B.2. Rearranging labels in score order

First take $0<=v<=bold(1)$. Arrange tokens by increasing score on intervals of lengths $q_i$ to obtain a nondecreasing step function $v(x)$ on $[0,1]$. Full information gives score $integral v thin d F$. For a given encoder the selector should choose a position of maximum conditional mean score. A lottery cannot improve the optimum of this linear objective over the best single rule.

Order labels by their conditional means and let $pi$ be their cumulative masses. A label occupying $[l,r]$ wins with probability $F(r)-F(l)$, resolving equal means in label order. Every unit of score mass assigned to it therefore has coefficient $(F(r)-F(l))/(r-l)$. These coefficients are nondecreasing.

#pagebreak()
= B.3. The weighted chord error

Suppose a higher score is paired with a smaller coefficient than a lower score. Swapping equal amounts of their probability mass increases the objective while preserving the label masses. Equivalently, fill the largest coefficient with the largest scores first, splitting a token at a boundary if necessary, and continue downwards. This finite transportation argument produces the consecutive quantile cells of $pi$. Their conditional means are in the required order, so the resulting decision is feasible. Conversely any such partition can be implemented by privately drawing a uniform point in the token's quantile interval.

For that partition the score is $integral v thin d(I_pi F)$. Integration by parts gives
$ h_infinity (v) - h_m (v) =
 min_(pi in Pi_m) integral_0^1 (I_pi F - F) thin d v . $ <scoregap>
The endpoint term vanishes, and the integrator $d v$ assigns mass to score jumps. All cells in this formula use ordinary chords. The absence of the initial flat cell reflects the fact that a nonnegative score objective can always select a label.

== Isolating negative scores

For signed $v<=bold(1)$ and $m>=2$, start with an optimal partition for $v_+$ using $m-1$ labels. Recode all tokens with nonpositive original score to one extra label that is never selected. If no positive label remains, decline. To see why this works, couple the old and new messages, choosing the highest occupied old label, with a fixed priority over positions for ties. If the winner had positive score, it survives and still wins. If it had zero clipped score, the new score is nonnegative. Thus the signed protocol earns at least $h_(m-1) (v_+)$.

Define $T_m$ to be the supremum of the right side of @scoregap over nondecreasing functions $v:[0,1] -> [0,1]$. Then
$ T_m <= R_"pub" <= T_(m-1) quad (m>=2). $ <sandwich>
The upper bound follows from @scoredual and the extra label. For the lower bound, choose $p$ to be the law of the highest-scoring proposal under full information. Then $alpha=1$. For any valid direct vector $a$, nonnegativity and $v<=bold(1)$ give
$ 1-sum_i a_i >= v dot (p-a) >= h_infinity (v)-h_m (v). $
A monotone score function can be uniformly approximated by finite step functions by rounding its values down. An error of $epsilon$ changes the score difference by at most $2epsilon$ uniformly in the partition. For actual hits one may also split each token into arbitrarily many copies with the same score and use @guess.

The score $v(x)=x^(k/2)$ recovers the lower bound in @integral. For the upper bound, the shifted partition of Section 7.3 controls the ordinary chord error pointwise in expectation. Integrating against $d v$, whose mass is at most one, gives the matching leading constant. The finite formula @main retains the cost of the first label exactly.

#pagebreak()
= Appendix C. Three successive proposals

This application fixes the transformation of the input list. Its information restriction matters even if the label budget is unlimited.

Draw three distinct tokens in order, each time sampling from $q$ renormalized on the remaining support. Assume at least three tokens of positive mass. Declare the $h$ largest positive masses heavy, breaking ties by index, or take all of them if fewer are available. Other supported tokens are light. Let $alpha_"SS"$ denote the unrestricted optimum on this successive list.

== C.1. The projection

Use the selective-replacement projection of [4]. Keep track of the set $S$ of original tokens consumed so far. At each step, give weight $1-q(S)$ to consuming the next unused token. Give weight $q_i$ to repeating each previously consumed light token $i$. Normalize these weights and stop after three auxiliary occurrences. The decision to consume the next token does not inspect it. Its conditional law is proportional to $q$ on the unseen tokens. Multiplying the transition probabilities shows that the auxiliary process removes only the heavy tokens that have appeared.

Heavy tokens report their identities separately. Each light occurrence uses one of $m$ labels through a common encoder with fresh private randomness, including on a repeat. Conditional on any public seed the same rule applies. The selector sees the auxiliary messages in order, and can return an auxiliary position or generate a replacement. It cannot see which positions were repeated or the unused suffix. A hit is measured against the *original* list.

#thm[Proposition 6.][With this projection, in either model the worst loss in actual hit probability relative to $alpha_"SS"$ is
$ Theta((h+1)^(-1)+m^(-2)). $
The constants are absolute. The result does not give the same lower bound for protocols that encode the original successive list directly.]

== C.2. Cost of the projection

Every auxiliary occurrence refers to an original token. If the auxiliary list has no repeats the two lists agree. At the second draw the repeat probability is at most $1/(h+1)$ since a light token has at least $h$ tokens of at least its own mass ahead of it. At the third draw, if both prior occurrences were light the probability is at most $2/(h+1)$. With one heavy and one light, at least $h-1$ heavy competitors remain, so the bound is $1/h<=2/(h+1)$ for $h>=1$. With two heavy tokens no repeat is possible. The full-information optima differ by at most $3/(h+1)$, by this coupling and the cut formula. For a general list law the latter uses the probability that the entire list lies in $S$ in place of $F(q(S))$.

#pagebreak()
= C.3. Cost of compressing the light tokens

We give the argument for $m>=2$ and positive total light mass $ell$. Otherwise use the trivial bound for $m=1$, or exact heavy identities when no light tokens remain. Set $w_i=q_i/ell$ on the light tokens. Conditional on the heavy tokens and the positions of light draws, the light identities in the auxiliary list are independent with law $w$.

For a set $B$ of heavy tokens let $g_B (z)$ be the probability that all three auxiliary draws belong to $B$ or to a light set of relative mass $z$. In the process with all light tokens collapsed to one symbol, let $b_j$ be the probability that every heavy occurrence is in $B$ and exactly $j$ occurrences are light. Then $g_B (z)=sum_(j=0)^3 b_j z^j$ for attainable $z$, which defines the extension to $[0,1]$. The coefficients are nonnegative and sum to at most one. Define
$ K(z)=max_B (g_B (z)-p(B)), quad C(t)=max_(0<=z<=1) (t z-K(z)). $
The slopes of the convex function $K$ lie in $[0,3]$. Hence $K(z)=max_(0<=t<=3)(t z-C(t))$, including at the endpoints. Applying the cut formula and interchanging the maximizations over $t$ and light subsets gives the full-information auxiliary deficit
$ max_(0<=t<=3)(J(t)-C(t)), quad J(t)=sum_(i " light")(t w_i-p_i)_+. $ <light>
Indeed, at a fixed $t$ one includes precisely the light terms of positive net contribution. No ordering of the heavy subsets is required.

Take $m$ knots including 0 and 3. Report the ratio $p_i/w_i$ by randomizing between adjacent knots with probabilities that preserve its mean. Cap ratios above 3 at the last knot. Give each light label target capacity equal to its knot times its total normalized light mass. Assign unused target mass to an unavailable symbol. The grouped curve is $I J$, the linear interpolant of $J$ at these knots, since each positive-part term is preserved there and the new breakpoints lie at knots. The upper envelope $K$ is unchanged.

A maximum flow on label lists selects positions up to the group capacities. Conditional on the full label list, each light identity has its within-label distribution, proportional to the light mass contributed. Thus the direct mass of each token is bounded by its target probability. Complete the marginal by drawing from the residual law as in Section 4.3. @light implies a loss of at most $max(I C-C)$, since $I J-C=I(J-C)+I C-C$.

To choose the knots, traverse the subgradient graph $(t,z)$ of $C$ from $(0,0)$ to $(3,1)$, including vertical pieces. These endpoints are valid because $K$ has supporting slopes 0 at 0 and 3 at 1. Divide $t/3+z$ into $m-1$ equal increments. On a cell of width $a$ and subgradient change $b$, the chord error is at most $(a b)/4$ by comparing the two secant slopes at any interior point. Since $a/3+b=2/(m-1)$, this is at most $3/(4(m-1)^2)$. Repeated knots cost nothing further.

#pagebreak()
= C.4. Two lower bounds

== The unused suffix

Let $r=max(h,2)$, take $2r$ equiprobable tokens and put the target uniformly on the first $r$. These are the eligible tokens for output. With full information one can always hit when an eligible token occurs, by symmetry. When none occurs, draw uniformly from the eligible tokens.

Consider the event that the first two auxiliary draws are distinct tokens in the second half and the third auxiliary draw repeats one of them. All second-half tokens are light. The probability of this event is
$ 1/2 dot (r-1)/(2r) dot 2/(2r) = (r-1)/(4r^2). $
Even if the selector learns the two consumed identities and the fact that the third draw repeated, the unused original token remains uniform over $2r-2$ possibilities. The full-information conditional hit probability is $r/(2r-2)$. A selector without the suffix can guess at most one eligible token and hit with probability at most $1/(2r-2)$. The conditional gap is at least one half. On every other event the selector is still bounded by the indicator that an eligible token occurs. This proves a loss of at least $(r-1)/(8r^2)$.

== The label budget

Take $n$ uniform tokens, with $n>h+3$, and let $p$ be the law of the largest index in the original successive list. Then $alpha_"SS"=1$. Assign score $v_i=(i/n)^(3/2)$ to token $i$. Couple the original list to three independent uniform draws by retaining them when distinct and resampling a successive list otherwise. The mismatch probability is at most $3/n$.

For an arbitrary projected protocol, run its light encoder on the independent draws, mapping heavy tokens to an arbitrary light label. The resulting direct-return policy is feasible for the independent *score* problem, which imposes no target constraint. Outside the events of a coupling mismatch, a projected repeat, or a heavy independent draw, the two policies can use identical private and public coins and so agree. The sum of these probabilities is at most
$ delta_n=3/n+3/(n-1)+(3h)/n. $
The contribution of direct returns to expected score on the successive list is at most $h_m (v)+delta_n$. Replacement hits add at most $(3m)/n+delta_n$ by the independent conditional guessing bound. The target score differs from $h_infinity (v)$ by at most $3/n$. Since scores lie in $[0,1]$, the miss probability dominates the target score minus the contribution on hits.

For fixed $h,m$, let $n$ grow. The score step function converges uniformly to $x^(3/2)$. @scoregap and the weighted lower bound of Section 7 give a loss of order at least $m^(-2)$, with a strictly positive integral minimum for each finite $m$. The larger of the two lower bounds is at least half their sum. Together with the upper bounds, this proves Proposition 6. #h(1fr)#done

#pagebreak()
= Appendix D. Reproducibility and disclosures

== D.1. Finite checks

The accompanying code runs with Python 3.10 or later. Run #raw("python -B checks/verify.py") from the directory containing the manuscript. The tests use rational arithmetic for the probability calculations. They provide finite checks of the arguments. The minimax identities and limits rely on the proofs.

#tbl((1.2fr,3.8fr),
 hd[Test],hd[What is checked],
 [Table 1],[All 25 ordered pairs under each of the two rules],
 [Sections 4–5],[120 plans and 29,393 paths of proposals and labels],
 [Section 4.1],[2,880 subset inequalities for sampled encoders],
 [Table 2],[All five quadratic pieces, including their maxima],
 [Appendix B],[225 tests of rearrangement and signed scores],
 [Appendix C],[24 successive orders and 396 marked paths])
#caption[*Table 3.* Counts refer to the supplied deterministic test suite. One path can include a randomized final decision, which the code integrates exactly.]

For each of the 120 plans the code computes a rank allocation and then enumerates proposal and label lists independently of the rank integrals. It checks each coordinate of the output law, the mass returned directly, the hit probability and the full-information cut. The runs include 84 exchanges and 95 cutoffs strictly inside a cell of the common refinement. The file #raw("plans.csv") records these quantities by input. A separate floating-point regression compares fixed-partition errors for $k in {2,3,4}$ and $m in {2,3,5,17}$ to stored values with absolute tolerance $10^(-10)$.

== D.2. A check with successive sampling

For $q=1/10 (4,3,2,1)$ and $p=1/50 (3,9,11,27)$, keep the first token heavy and use the three light knots $0,3/2,3$. The code enumerates the projection and checks its law against the process that removes only heavy tokens. Each of three maximum flows is checked against every cut.

The full-information optima on the original and auxiliary lists are $3817/4200$ and $1423/1800$, respectively. The grouped flow returns an auxiliary position with probability $865063/1125000 approx 0.76894$. Taking the first occurrence of the chosen label and sampling from the residual law on decline gives an actual hit probability of $9639083168/11853515625 approx 0.81318$ on the original list. This last number depends on the choice of flow and tie rule.

== D.3. Scope and disclosure

OpenAI Codex developed the arguments, wrote and ran the code, and drafted the manuscript. This appendix uses synthetic tables. Appendices E and F use model outputs. The work has not undergone external peer review.

#pagebreak()
= D.4. Formal and numerical checks

== Which parts have been checked in Lean?

The Mathlib development uses Lean 4.33.1. It proves the finite minimax identity and both limits in Theorem 1, including the passage from hidden tokens to partitions and back. The proof of the limits bounds curvature on successive blocks. It matches finitely many moments of a random shift, then uses compactness to obtain a single law for all test points. This route differs from the change of variable in Section 7.

For two independent proposals and three labels, the formalization proves the exact optimum and uniqueness of the optimal partition law in Theorem 4A. It also proves the finite-support bounds of Corollary 4B and the threshold in Theorem 4C. The latter covers every fixed proposal count of at least two. The proof of uniqueness uses secant inequalities. The accompanying theorem map lists the statements and assumptions.

The standalone file #raw("FiniteLabels.lean") uses only Init in Lean 4.8.0. It checks Table 1, the two-rule bound in Table 2, and the smaller pair of rational certificates in Section 6.10. The finer bracket with 2,048 intervals uses Python rational arithmetic.

Coverage of Proposition 6 is partial. Lean checks the projection law, repeat bound, light-token compression inequality and conditional selector construction. The capacity argument still needs to connect these results. The two lower bounds and the alternative score argument in Appendix B remain paper proofs. Kernel replay is relative to the imported libraries. These checks give no guarantee about floating-point execution or speed.

== A failure of floating-point arithmetic

In the two-proposal implementation, a zero-rate label is supposed to be declined even if it occurs twice. Consider $q_0=2^(-600)$ and $q_j=2^(-j)$ for $1<=j<=600$. Transfer $q_0$ to token 600 to obtain $p$. Both laws sum to one exactly. The probability of two occurrences of token zero is $2^(-1200)>0$, which rounds to zero in binary64. An earlier implementation could consequently treat the first cell as fully returnable. With eight labels, providing that pair to the old code returned token zero even though $p_0=0$.

The revised implementation detects a nonempty first cell whose squared mass vanishes and stops before selecting a position. It also forbids direct returns from the zero-rate cell and reports a missing residual instead of returning a default index. The companion rational implementation supports this input and uses fresh independent marks on repeats. Use it for the entire input law when exact arithmetic is required. Switching protocols only on selected proposal lists can change the target law.

The regression suite checks 400 rational input and budget combinations, 1,440 sampled duplicate pairs and 120 inputs close to rounding thresholds. These tests do not bound every possible error in finite precision.

#pagebreak()
= Appendix E. A CPU experiment

Does a smaller loss pay for the extra work? We timed a *fixed* two-proposal encoder on TinyStories [14] with the 1M draft and 8M target variants. Section E.3 evaluates the lottery in Theorem 4A separately, without timing it. Its purpose is to separate the cost of verification from that of generating a sequence.

== E.1. A linear-time fixed encoder

For $m>=2$ use knots $s_j=4j/(2m-1)$, $0<=j<m$. Clip each positive-proposal ratio $p_i/q_i$ at the last knot, then randomize between adjacent knots while preserving the clipped mean. Sum the fractional allocations into label masses $Q_j$. Use capacities $s_j Q_j$. The preliminary labels may be reassigned by independent private randomization before the selector receives the final labels.

Write $x_j$ for the cumulative masses, and $D_g$ for the maximum of $x_j^2-sum_(u<=j) s_u Q_u$ including the empty prefix. Use the construction of Appendix A on this grouped table. Take the polygon through $(x_j,(x_j^2-D_g)_+)$. Its prefix values respect the capacities by definition of $D_g$. Implement its slopes using Lemma 3. Start from the identity matrix of group assignments. Always use the earliest slack row. Each exchange retires one slack row or resolves one excess, so there are $O(m)$ exchanges. Record their two transition probabilities. To sample the final rank cell for a preliminary label, apply these transitions in reverse chronological order. Indeed, left multiplication by each new row operation places it first in the product sampled by a row vector. Only the two sampled paths are needed. This uses $O(|V|+m)$ time and $O(m)$ extra space, including a possible residual scan.

For completeness, the full deficit equals $max_(0<=t<=2)(J(t)-t^2/4)$ for $J(t)=sum_i (t q_i-p_i)_+$ by maximizing $t x-t^2/4$ to recover $x^2$ in @cut. The grouped curve interpolates $J$ at the knots and then has slope one, by construction. On a knot interval of length $d$, the extra deficit is at most the chord error $d^2/16$ of $t^2/4$. Beyond the last knot the extra cost is at most $(2-s_(m-1))^2/4$. Both bounds are $1/(2m-1)^2$. Each final direct rate on a preliminary label respects its capacity. Thus the resulting token-level direct mass is at most $p_i$ by the rounding rule. Complete with the residual law.

For the sequential baseline the first rejection has mass $z=sum_i (p_i-q_i)_+$. For $z>0$ the next target is $(p-q)_+/z$. After the second attempt the remaining mass is $sum_i ((p_i-q_i)_+ - z q_i)_+$. A rejected token has zero remaining target mass. Consequently direct return and actual hit agree for this baseline. The label protocol can have extra hits on replacement.

The two histogram implementations differ in where the final ratio is clipped. One tests saturation before division. The other bounds the quotient before converting to a bin index. Both use the same numerical safeguards. The full path is specified in the accompanying runtime code.

#pagebreak()
= E.2. Results and limits of the experiment

We evaluated all methods on 128 contexts from eight prompts, using 16 successive target-only positions per prompt. The verifier timings average 1,024 calls per method on matched independent proposals. Each call includes fresh plan construction and any replacement. The direct probabilities are computed from the two distributions.

#tbl((1.85fr,1fr,1fr,1fr),hd[Method],hd[Direct],hd[Mean, µs],hd[Median, µs],
 [Sequential rejection],[75.2304%],[55.73],[12.95],
 [8 labels, reference],[80.2636%],[358.27],[334.70],
 [8 labels, revised],[80.2636%],[239.97],[214.30],
 [32 labels, reference],[80.4535%],[361.93],[332.95],
 [32 labels, revised],[80.4535%],[242.56],[216.00])
#caption[*Table 4.* The unrestricted two-proposal optimum averages 80.4574%. With matched seeds, the two histogram implementations agreed on the selected token and direct action at each budget in all timed calls.]

The revised implementation spent about one third less time in the verifier. Reducing the label budget from 32 to 8 saved only 2.60 microseconds on average. The central 95% of the prompt bootstrap ratios of mean latencies for 8 versus 32 labels was 0.960 to 1.019. Both budgets still require a vocabulary scan.

For complete generation we used a single CPU thread, batch size one, full softmax at temperature one and a depth-one tree mask [15]. The target evaluates the current prefix and the distinct proposed children together. On a hit we commit the matching cache entry and sample a fresh bonus token from that branch. Each method generated 40 tokens for each of eight prompts and three seeds. Timing includes prompt processing, draft and target passes, sampling and cache updates. Generated histories may diverge.

#tbl((1.85fr,1fr,1fr,1fr),hd[Method],hd[Calls],hd[Hits],hd[Tokens/s],
 [Target only],[960],[—],[121.60],
 [Sequential rejection],[559],[401],[100.20],
 [8 labels, revised],[541],[419],[102.83],
 [32 labels, revised],[546],[414],[100.56],
 [Greedy, changed law],[549],[411],[100.96])
#caption[*Table 5.* Calls exclude prefill. Each row emits 960 tokens. Hits include replacement matches. Greedy [1] proposes the top token and samples one alternative.]

The fastest speculative method here was still slower than ordinary generation. These timings concern small checkpoints on a shared CPU. Eight hand-written prompts give little basis for generalization. Appendix F tests the fixed encoder on a GPU. Neither experiment times public randomization.

#pagebreak()
= E.3. Evaluating the new profiles on model inputs

Theorem 4A optimizes a worst case over input laws. What does its distribution of knots do on the very same 128 contexts? We can compute the direct return guaranteed by Theorem 2 without sampling a seed. This separates the quality of the allocation from the cost of implementing it.

Sort the positive-proposal tokens by increasing $p_i/q_i$. Let $(x_j,y_j)$ be their prefix masses under $q$ and $p$, including the empty prefix. Appendix A gives the direct return of the rank construction as
$ 1-max_j (B_lambda (x_j)-y_j). $
For the continuous optimum we integrate the two positive parts in Section 6.5. For the 32-rule scheme we merge the changes of slope and evaluate the resulting polygon at the same prefixes. All probabilities in this comparison are numerical evaluations. The full-information value agrees with the earlier calculation on every row within $2 dot 10^(-10)$.

#tbl((2.1fr,1fr,0.75fr,0.75fr),hd[Three-label method],hd[Mean direct],hd[Higher],hd[Lower],
 [Fixed rank partition],[77.6117%],[—],[—],
 [Two partitions from Table 2],[77.6433%],[124],[4],
 [32 equal weights],[77.5970%],[106],[22],
 [Continuous optimum],[77.5967%],[106],[22],
 [Fixed ratio grid of E.1],[78.1362%],[33],[0])
#caption[*Table 6.* Counts compare with the fixed rank partition at knots $0.2$ and $0.6$, using an absolute tolerance of $10^(-10)$. The ratio grid uses the same label budget but allocates to input-dependent group masses. All three-label methods here use the same independent proposal law.]

The continuous law gives a higher direct probability on most contexts yet a slightly lower average. Its largest gain over fixed rank was 0.2365 percentage points. Its largest loss was 3.0656 points, on the second position of the eighth prompt. There the fixed partition delivered 63.2564% and the continuous law delivered 60.1908%. Their common full-information ceiling was 63.9543%.

A verifier that knows both distributions can compare these constructions before inspecting the proposals and select the one with the larger guaranteed direct probability. That selection has a computational cost. Table 6 concerns direct probabilities only. It supplies neither a timing result nor the best possible hit probability for that input.

#pagebreak()
= Appendix F. Device-resident verification

The fixed encoder in Section E.1 returned more proposals directly than sequential rejection on both targets. Neither speculative method beat target-only generation. We examine where the extra time went by replaying the same generated sequences with the verification decision supplied in advance.

== F.1. How much does a short label buy?

We used the TinyStories 1M draft with the 8M and 28M targets [14] on a GeForce RTX 4060 Laptop GPU. Each target supplied 16 successive positions per prompt under ordinary sampling. On each of the 128 contexts per target we evaluated eight independent proposal pairs, sharing each pair across methods. We computed direct probabilities from the distributions and timed verification with CUDA events on resident probabilities. The contexts differ from the CPU run and between targets.

#tbl((1.95fr,1fr,1fr,1fr,1fr),hd[Method],hd[8M direct],hd[8M µs],hd[28M direct],hd[28M µs],
 [Sequential rejection],[73.6964%],[268.58],[72.7212%],[75.22],
 [8 labels],[79.1630%],[276.18],[77.5958%],[76.51],
 [32 labels],[79.3302%],[486.42],[77.7403%],[127.68],
 [128 labels],[79.3334%],[1218.58],[77.7441%],[332.37],
 [Full optimum],[79.3334%],[—],[77.7442%],[—])
#caption[*Table 7.* Means over 1,024 matched calls per method and target. The full optimum is calculated separately. Equal rounded percentages can mask a positive gap. Clocks were uncontrolled. The same rejection routine on equally long arrays took very different times across sessions. Compare methods within each session.]

== F.2. Does generation get faster?

Each method emitted 40 tokens for each of eight prompts and three seeds, with method order shuffled within blocks. We timed prefill, model passes, sampling, cache updates and output transfer. The target evaluates both siblings even on a repeat. Each hit supplies a second token sampled on the winning branch. The final single slot uses ordinary generation.

#tbl((1.95fr,1fr,1fr,1fr,1fr),hd[Method],hd[8M calls],hd[8M tok/s],hd[28M calls],hd[28M tok/s],
 [Target only],[960],[435.52],[960],[512.53],
 [One proposal],[592],[338.21],[589],[446.21],
 [Sequential rejection],[555],[349.69],[569],[453.72],
 [8 labels],[556],[360.01],[557],[464.54],
 [32 labels],[543],[366.22],[565],[452.40],
 [128 labels],[544],[336.77],[553],[440.35],
 [Greedy, changed law],[545],[361.23],[554],[460.89])
#caption[*Table 8.* Each row generates 960 tokens per target. Calls exclude prefill. Actual hits equal 960 minus calls. Generated histories can differ by method. Greedy changes the proposal law as in Table 5.]

#pagebreak()
= F.3. What if selection took almost no time?

We replaced the verifier with a lookup of the token chosen on a previous run. The lookup skips normalization of the current target logits, verification and the associated output check. Draft sampling, target logits for the prefix and both proposals, branch processing and bonus sampling still run. The lookup needs advance knowledge of the answer. It serves only to locate costs on these paths.

We timed the actual selectors again alongside the lookups and ordinary generation in a fresh randomized order. The output digests, target calls, hit counts and numbers of attempts agreed with the corresponding paths in Table 8 for all 120 runs per target.

#tbl((0.80fr,1.1fr,1fr,1fr,1fr,1fr),hd[Target],hd[Target only],hd[8 labels],hd[Replay 8],hd[32 labels],hd[Replay 32],
 [8M],[481.38],[374.65],[423.62],[365.47],[431.06],
 [28M],[511.36],[466.47],[543.33],[448.38],[538.11])
#caption[*Table 9.* Tokens per second in a separate matched replay experiment. Every timing includes 960 generated tokens. Each replay uses the recorded decisions at the corresponding label budget.]

For the 8M target, both lookups still trailed ordinary generation. For the 28M target, the eight-label run would have needed to save 0.181 seconds over 960 tokens to tie ordinary generation. The lookup saved 0.291 seconds. Closing the gap would therefore require about 62% of that measured saving if other costs held fixed. Timing differences between full runs include scheduling and synchronization effects. This comparison gives neither a kernel time nor a speed limit.

== F.4. Uncertainty and numerical checks

For eight labels versus sequential rejection in Table 8, the central 95% of throughput ratios under prompt resampling ran from 0.957 to 1.107 on 8M and 0.982 to 1.064 on 28M. We kept all three seeds together and weighted all 6,435 prompt multiplicity vectors. Eight prompts and one laptop give limited evidence for other workloads.

A preliminary histogram summed contributions in variable order. A rounding difference inserted a tiny exchange and shifted the random draws used by later exchanges. The reported version uses fixed summation order. Twenty repeats of the affected case gave the same token digest. On the archived model inputs, reconstructed label channels had maximum coordinate error below $3 dot 10^(-14)$. The cached and full passes of the same implementation differed by less than $5 dot 10^(-6)$ in total variation on the cache tests. These are numerical checks. The exact guarantees concern the mathematical protocol.

#pagebreak()
= F.5. How often must the host read progress?

An ordinary decoding round emits one token. A speculative round emits one or two. Reading the device counter after every round forces the host to wait, even when the sequence is far from its length limit. Can either method benefit more from waiting less often?

With 40 slots left, we queue 20 speculative rounds before reading the counter. If 13 rounds hit, 33 slots have been filled. We can queue three more rounds with seven slots left. In general, we queue half the remaining length rounded down, then read progress again. A final single slot uses ordinary sampling. Target-only decoding can queue the whole request at once. The device still runs one graph per round, with the same sampling operations.

#tbl((0.74fr,1.42fr,0.78fr,0.84fr,0.95fr,1.04fr,0.80fr,1.65fr),hd[Target],hd[Method],hd[Reads\ single],hd[Reads\ grouped],hd[tok/s\ single],hd[tok/s\ grouped],hd[Ratio],hd[95% range],
 [8M],[Target only],[960],[24],[671.59],[733.85],[1.093],[1.064 to 1.124],
 [8M],[Rejection],[555],[65],[537.53],[556.96],[1.036],[1.022 to 1.049],
 [8M],[8 labels],[556],[71],[532.16],[554.83],[1.043],[1.029 to 1.057],
 [28M],[Target only],[960],[24],[513.79],[553.23],[1.077],[1.069 to 1.086],
 [28M],[Rejection],[569],[69],[460.23],[477.36],[1.037],[1.026 to 1.051],
 [28M],[8 labels],[557],[70],[465.37],[483.61],[1.039],[1.027 to 1.052])
#caption[*Table 10.* Single means polling after each round. Grouped means polling after a block of rounds. Reads count host requests for progress over 24 generations. Each throughput uses 960 tokens. Ratios divide grouped throughput by per-round throughput. Ranges resample whole prompts as in Section F.4.]

== A matched comparison

We shuffled all six combinations within each prompt and seed block on each target. We kept the device, token budget and timing boundaries of Section F.2. This experiment used PyTorch 2.15.0+cu132 on Windows. Timings include prefill and final output transfer and exclude model loading, graph capture and hashing. Compare the two schedules within this experiment. Machine clocks varied across sessions.

We reset the device seed for each generation. All 144 pairs agreed on the 64-bit output digest, round and attempt counts, direct returns, hits and end-of-sequence counts. The same fields also matched the corresponding Table 8 runs. These checks cannot recover the full token sequences or establish equality of output distributions.

== The baseline gains more

Eight-label throughput rose by about 4% on each target. Target-only throughput rose by about 9% and 8%, respectively. After grouping, eight labels reached 75.6% and 87.4% of target-only throughput. Against grouped rejection, the prompt ranges for the ratios were 0.953 to 1.032 and 0.974 to 1.051. Both include one.

The experiment uses one request at a time and counts end-of-sequence tokens toward a fixed length. It does not measure immediate stopping, streaming latency or concurrent requests.

#pagebreak()
= References
#let refrow(n,txt,url) = block(width:100%,below:10pt)[
 #set text(size:10.8pt)
 #set par(leading:0.56em,justify:false)
 #grid(columns:(24pt,1fr),
    [#text(fill:green,weight:"bold")[#n.]],
    [#txt #link(url)[Source]])
]
#refrow(1,[Z. Hu et al. #emph[Towards Optimal Multi-draft Speculative Decoding]. arXiv:2502.18779v2, 2026. § 4.],"https://arxiv.org/abs/2502.18779v2")
#refrow(2,[A. Khisti et al. #emph[Multi-Draft Speculative Sampling: Canonical Decomposition and Theoretical Limits]. arXiv:2410.18234v2, 2025.],"https://arxiv.org/abs/2410.18234v2")
#refrow(3,[R. K. Thomas and A. Pal. #emph[Global Resolution: Optimal Multi-Draft Speculative Sampling via Convex Minimization]. arXiv:2511.15898, 2025.],"https://arxiv.org/abs/2511.15898")
#refrow(4,[J. Prajapati (infinityscroll). #emph[Speculative decoding counterexamples]. Public research repository, commit #text(size:9.4pt)[ded77311], 2026. #link("https://github.com/infinityscroll/speculative-decoding-counterexamples/blob/ded77311d1d233e217dfb25ebcce2a0818eb8e79/grouped/PROOF.md")[Selective replacement], #link("https://github.com/infinityscroll/speculative-decoding-counterexamples/blob/ded77311d1d233e217dfb25ebcce2a0818eb8e79/grouped/GROUPS.md")[grouping] and #link("https://github.com/infinityscroll/speculative-decoding-counterexamples/blob/ded77311d1d233e217dfb25ebcce2a0818eb8e79/verifier/THEOREM.md")[verification].],"https://github.com/infinityscroll/speculative-decoding-counterexamples/tree/ded77311d1d233e217dfb25ebcce2a0818eb8e79")
#refrow(5,[V. Doroshenko, B. Ghazi, P. Kamath, R. Kumar and P. Manurangsi. #emph[Connect the Dots: Tighter Discrete Approximations of Privacy Loss Distributions]. PoPETs 2022(4), 552–570. Lem. 4.1.],"https://arxiv.org/abs/2207.04380")
#refrow(6,[A. Kartowsky and I. Tal. #emph[Greedy-Merge Degrading has Optimal Power-Law]. arXiv:1703.04923, 2017. Theorem 13.],"https://arxiv.org/pdf/1703.04923#page=11")
#refrow(7,[G. Rote. #emph[The convergence rate of the Sandwich algorithm for approximating convex functions]. Computing 48, 337–361, 1992.],"https://doi.org/10.1007/BF02238642")
#refrow(8,[L. Blumrosen, N. Nisan and I. Segal. #emph[Auctions with Severely Bounded Communication]. Journal of Artificial Intelligence Research 28, 233–266, 2007. § 5 and footnote 20.],"https://arxiv.org/pdf/1110.2733#page=24")
#refrow(9,[S. Torabi and J. M. Walsh. #emph[Distributed Lossy Interactive Function Computation]. Allerton, 2016. Eq. (32).],"https://faculty.coe.drexel.edu/jwalsh/TorabiAllerton16.pdf#page=8")
#refrow(10,[A. Kleiner, B. Moldovanu and P. Strack. #emph[Extreme Points and Majorization: Economic Applications]. Econometrica 89(4), 1557–1593, 2021. Theorem 3.],"https://doi.org/10.3982/ECTA18312")
#refrow(11,[Y. Cai, C. Daskalakis and S. M. Weinberg. #emph[A Constructive Approach to Reduced-Form Auctions with Applications to Multi-Item Mechanism Design]. arXiv:1112.4572v2, 2017.],"https://arxiv.org/abs/1112.4572")
#refrow(12,[R. Ben Basat, M. Mitzenmacher and S. Vargaftik. #emph[How to Send a Real Number Using a Single Bit (And Some Shared Randomness)]. ICALP, 2021.],"https://doi.org/10.4230/LIPIcs.ICALP.2021.25")
#refrow(13,[J. Rowan, B. Phan and A. Khisti. #emph[List-Level Distribution Coupling with Applications to Speculative Decoding and Lossy Compression]. arXiv:2506.05632v3, 2026.],"https://arxiv.org/abs/2506.05632v3")
#refrow(14,[R. Eldan and Y. Li. #emph[TinyStories: How Small Can Language Models Be and Still Speak Coherent English?] arXiv:2305.07759, 2023.],"https://arxiv.org/abs/2305.07759")
#refrow(15,[X. Miao et al. #emph[SpecInfer: Accelerating Large Language Model Serving with Tree-based Speculative Inference and Verification]. ASPLOS, 2024.],"https://arxiv.org/abs/2305.09781")
