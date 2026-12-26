#set document(title: "The 27-card trick with a running count", author: "PythonProgrammer77 with Codex")
#let ink = rgb("#142d41")
#let sea = rgb("#00665d")
#let grey = rgb("#52697a")
#let sans = "DejaVu Sans"
#set page(paper: "us-letter", margin: (left: .89in, right: .89in, top: .85in, bottom: .81in),
  header: [#set text(font:sans,size:8.2pt,fill:sea)
    *MO 504530* #h(1fr) COMBINATORICS #h(0.7em) / #h(0.7em) CARD TRICKS
    #v(3.5pt)#line(length: 100%, stroke: 0.6pt + sea)],
  footer: [#set text(font:sans,size:8.3pt,fill:grey)
    #line(length: 100%, stroke: 0.45pt + luma(190))
    #link("https://lefttosolve.com/p/mo-504530")[Left to Solve · mo-504530] #h(1fr) #context counter(page).display() / 1])
#set text(size:12.35pt,fill:ink)
#set par(leading:0.66em,spacing:1.12em)
#show link: set text(fill:sea)
#show heading.where(level:1): it=>block(above:0pt,below:9pt,text(font:sans,size:18.8pt,weight:"bold",fill:ink,it.body))
#show heading.where(level:2): it=>block(above:11pt,below:9pt,text(font:sans,size:14.4pt,weight:"bold",fill:sea,it.body))
#let theorem(x) = block(fill:rgb("#e8f5f1"),inset:(x:11pt,y:8pt),stroke:(left:2pt+sea),width:100%,x)
#let horizontalrule = line(length:100%,stroke:0.45pt+luma(185))
= The 27-card trick with a running count
<the-27-card-trick-with-a-running-count>
#link("https://mathoverflow.net/questions/504530")[An answer to MathOverflow 504530]
· PythonProgrammer77 with Codex

Agree on a fixed order of the whole deck. For example, take clubs,
diamonds, hearts, spades, each from ace to king. Number these cards from
1 to 52. The spectator can arrange the 27 chosen cards in any order.

#theorem[#strong[The rule.] Scan the deck in the agreed order. Start at zero. Add
one if the card is showing and subtract one otherwise. Include the
initial zero among the possible maxima.]

#strong[Assistant.] Remember the card where the tally first reaches its
highest value. Turn that card face down in its original place. When
tracking the running high, update only for a strict improvement.

#strong[Magician.] Repeat the scan using just the 26 visible cards.
Remember the last index at the highest tally, updating even on a tie.
Announce the next card in the agreed deck order. A peak at index zero
means card one.

== A seven-card rehearsal
<a-seven-card-rehearsal>
Use a deck numbered 1 to 7. The spectator lays down $6 \, 3 \, 1 \, 2$.
The two scans are

#align(center,table(
columns:(7.7em,)+(2.25em,)*8, inset:4pt, align:(x,y)=>if x==0{left}else{center},
stroke:none,fill:(x,y)=> if (x==4 and y==1) or (x==3 and y==2) {sea} else if y==0 {rgb("#e8f5f1")} else {none},
[*Index*],[0],[1],[2],[3],[4],[5],[6],[7],
[Assistant],[0],[1],[2],[#text(white)[*3*]],[2],[1],[2],[1],
[Magician],[0],[1],[#text(white)[*2*]],[1],[0],[−1],[0],[−1]))

The first peak is at 3, so the assistant turns down the second card in
the row. The magician sees
$6 \, med square.stroked.tiny \, med 1 \, med 2$. The last peak is at 2,
and the next label is 3.

== Why it always works
<why-it-always-works>
For any deck of size $n$ and chosen set $S$ of size $m > n \/ 2$, the
final tally $2 m - n$ is positive. Let the first maximum $M$ occur at
index $j$. It was reached by an up-step, so card $j$ is present and the
preceding tally is $M - 1$.

Turning it down changes that up-step to a down-step. Every tally from
index $j$ onward falls by two, to at most $M - 2$. Earlier tallies are
unchanged and at most $M - 1$, with equality at $j - 1$. Thus the last
maximum of the visible scan is exactly $j - 1$. Even the position of the
gap is unnecessary for decoding.

With a presence table each scan takes linear time and a running count, a
best value and an index. The threshold is sharp. After fixing $m - 1$
visible cards there are $n - m + 1$ possible completions for each gap,
whereas each full row has only $m$ choices of gap. Counting incidences
requires $m gt.eq n - m + 1$.
