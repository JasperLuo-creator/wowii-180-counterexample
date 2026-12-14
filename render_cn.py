"""Rebuild the Chinese manuscript with ReportLab and the listed Windows fonts."""
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as fm
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor as color
from reportlab.lib.pagesizes import A4
from pathlib import Path
from math import hypot

folder=Path(__file__).resolve().parent
for family,filename in [('cn','msyh.ttc'),('bd','msyhbd.ttc'),('latin','arial.ttf'),('lb','arialbd.ttf'),('u','ARIALUNI.TTF'),('num','georgia.ttf')]:
    fm.registerFont(TTFont(family,'C:/Windows/Fonts/'+filename))
W,H=A4
doc=canvas.Canvas(str(folder/'Graffiti180-CN.pdf'),pagesize=A4,pageCompression=1,invariant=1)
doc.setTitle('Graffiti.pc 第 180 号猜想的反例与无界差距')
doc.setAuthor('Graph theory research project | AI-assisted preprint')
ink='#152e46'; soft='#486076'; jade='#006962'; och='#a64421'; light='#eaf5f3'; gray='#f2f5f8'; line='#ccdadf'; white='#ffffff'
l=44;r=W-l;w=r-l
subs={'₀':'0','₁':'1','₂':'2','ⱼ':'j','ℓ':'l'}
def parts(s,f,fs):
    group = ''
    for ch in s:
        if ch in subs:
            if group: yield group,f,fs,0
            group=''
            yield subs[ch],"latin",fs*.77,fs*.2
        else:
            group+=ch
    if group: yield group,f,fs,0
def measure(s,f,fs):
    return sum(fm.stringWidth(a,b,c) for a,b,c,d in parts(s,f,fs))
def text(x,y,s,fs=10.5,f='cn',col=ink,align=0):
    doc.setFillColor(color(col));doc.setFont(f,fs)
    width=measure(s,f,fs)
    left=x-width*align
    assert left>=16 and left+width<=W-16,(page,s,width,left)
    for ch in set(s):
        if ch not in subs and ord(ch)>127 and ord(ch) not in fm.getFont(f).face.charWidths:
            bad.add((ch,f))
    for a,b,c,d in parts(s,f,fs):
        doc.setFont(b,c)
        doc.drawString(left,H-y-d,a)
        left+=fm.stringWidth(a,b,c)
def rect(x,y,a,b,c):
    doc.setFillColor(color(c));doc.rect(x,H-y-b,a,b,fill=1,stroke=0)
def seg(x,y,u,v,c=line,t=.7):
    doc.setStrokeColor(color(c));doc.setLineWidth(t);doc.line(x,H-y,u,H-v)
def para(y,s,fs=10.6,leading=17.5,x=l,width=w,col=ink):
    buf=''
    for ch in s:
        if measure(buf+ch,'cn',fs)>width-7 and ch not in '，。？！、）】”':
            text(x,y,buf,fs,'cn',col);buf='';y+=leading
        buf+=ch
    if buf:text(x,y,buf,fs,'cn',col)
    return y+leading
def head(i,section,title):
    global page
    page=i
    text(l,32,'DISCRETE MATHEMATICS   /   GRAFFITI.PC  180',8.4,'lb',jade)
    text(r,32,section,9,'bd',soft,1);seg(l,44,r,44)
    text(l,83,title,22,'bd');seg(l,795,r,795)
    text(l,814,'组合数学研究预稿    /    2026 年 12 月 14 日    /    待同行复核',8.1,'cn',soft)
    text(r,814,f'{i:02}   /   06',8.5,'lb',jade,1)
def sub(y,s):
    text(l,y,s,13,'bd',jade)
def eq(y,s,fs=13):
    text(W/2,y,s,fs,'u',ink,.5)
def data(y,rows,frac,h=26,fs=10):
    for i,row in enumerate(rows):
        rect(l,y,w,h,ink if not i else (gray if i%2 else white))
        for a,b,s in zip(frac,frac[1:]+[1],row):
            f='bd' if not i else 'cn'
            assert fm.stringWidth(s,f,fs)<(b-a)*w-6,(s,fs,(b-a)*w)
            text(l+8+w*a,y+h/2+fs*.35,s,fs,f,white if i==0 else ink)
        y+=h
    seg(l,y,r,y)
def dot(x,y,name,chosen=False,rad=11):
    doc.setFillColor(color(jade if chosen else ink));doc.circle(x,H-y,rad,fill=1,stroke=0)
    text(x,y+3.5,name,10.8,'lb',white,.5)
def port(x,y,a,b):
    seg(x,y,a,b,jade,1.4)
    doc.setFillColor(color(white));doc.setStrokeColor(color(jade));doc.setLineWidth(1.6)
    doc.circle((x+a)/2,H-(y+b)/2,4,stroke=1,fill=1)
def end():
    doc.showPage()
bad=set()
head(1,'主要结论','Graffiti.pc 第 180 号猜想的反例')
text(l,110,'一个 81 顶点的连通简单图，以及差距可以任意大的图族',12.3,'cn',soft)
rect(l,136,w,112,light)
text(l+17,160,'定理    对每个正整数 k，都存在一张有 3 + 78k 个顶点的连通简单图，使',11.1,'bd',jade)
eq(192,'L + b = 5 + 107k     <     5 + 108k = 1 + α + M',17)
text(l+17,229,'原猜想要求左边大于或等于右边。取 k = 1，实际得到 112 < 113。',11,'cn')
sub(281,'原题与参数')
para(305,'2005 年 8 月 8 日公布的 Written on the Wall II 第 180 题询问，对每张至少有两个顶点的有限简单连通图，以下不等式是否恒成立。四个参数均取各自的最优值。')
eq(354,'L(G) + b(G) ≥ 1 + α(G) + M(G)',14.5)
data(372,[['参数','定义','整个图族','k = 1'],['L','一棵生成树最多能有多少片叶子','2 + 42k','44'],['b','诱导二分子图的最大顶点数','3 + 65k','68'],['α','最大独立集的顶点数','2 + 48k','50'],['M','从同一起点出发，偶距离顶点数的最大值','2 + 60k','62']],[0,.12,.67,.87],26,10.1)
sub(539,'证明的关键')
y=para(563,'图中有许多度为 2 的顶点。二分子图如果保留其中一个顶点，就会迫使它的两个已保留邻点同色。相同的结构在生成树里又会消耗内部顶点。两种限制叠加，刚好让每份构造贡献一个单位的差距。')
para(y+9,'第 2 页给出全部顶点和边。第 3 页确定 M、α 和 b。第 4 至 5 页用连通支配集求出 L。纸笔证明适用于所有正整数 k，无需依赖计算机搜索。')
rect(l,704,w,64,gray)
text(l+14,727,'复核范围',10.4,'bd',ink)
para(747,'已用独立程序重算四个参数，Lean 核验了部分证明。尚未经外部同行评议，未主张反例最小或享有首发优先权。',9.2,14,l+14,w-28,soft)
end()
head(2,'构造','01   如何重建这张图')
para(111,'把“在两点间加一个中间点”记为这两点分别与一个全新的度 2 顶点相连。每次使用不同的中间点。除特别说明的点外，各份构造互不重叠。下文列出了所有的边。')
sub(163,'公共部分与每份构造')
y=para(188,'先取 q、它的叶子 r 和顶点 z。另建 k 份相同的结构。每份中 j 和 i 均取 0、1，标签编号取 0、1、2。下标只在当前一份内有效。')
y=para(y+15,'①  令 d、y、b₀、b₁、b₂ 两两相邻。在 q、d 间加一个中间点。再增加 v₀、v₁、v₂，将每个 v 与下标相同的 b 相连。')
y=para(y+15,'②  对每个 j，增加点 aⱼ、uⱼ 和边 aⱼ uⱼ。再加一条四点路 Wⱼ，顶点依次编号 0、1、2、3。两端标 j，中间两点标 2。把每个路顶点接到下标等于其标签的 v 点。两条路之间没有边。')
y=para(y+15,'③  对每个 (j, i)，增加 p、t、o、x 四个点，连边 uⱼ x 和 xo。在 q 与 p、p 与 t、p 与 x 之间各加一个中间点。取 Wⱼ 中编号 2i 和 2i + 1 的相邻两点 w、w′，各自再通过不同的中间点分别连接到 t 和 o。每组用了 7 个中间点。')
assert y<418,y
rect(l,423,w,152,gray)
pt={'p':(90,478),'t':(188,478),'o':(368,478),'x':(90,541),'w':(270,445),'w′':(270,515)}
for a,b in [('p','x'),('p','t'),('t','w'),('t','w′'),('w','o'),('w′','o')]:
    port(*pt[a],*pt[b])
seg(*pt['w'],*pt['w′'],ink,1.5)
seg(90,541,368,541,ink,1.5);seg(368,541,368,478,ink,1.5)
for a,p in pt.items():
    dot(*p,a.replace('′',"'"),a in ('w','w′'))
text(405,460,'一组局部结构',10,'bd',jade)
text(405,483,'空心圆为中间点。',9.1,'cn',soft)
text(405,504,'折线 xo 是一条边。',9.1,'cn',soft)
text(405,525,'仅画出六个核心点',9.1,'cn',soft)
text(405,540,'及其内部连接。',9.1,'cn',soft)
sub(607,'完成构造与计数')
y=para(630,'把 q、z 和所有份中共 2k 个 a 点合成一个团，即任意两点间都有边。令 Q 包含 q 和所有 d、p、t、o。给 Q 中每一点各加一个私有叶子，q 已有 r，不重复添加。')
y=para(y+6,'令 S 包含全部叶子、全部中间点、z 和所有 y。令 T 包含所有 u、v。每份有 29 个中间点，另有 22 个点在 Q 与 S 之外。于是')
eq(726,'|Q| = 1 + 13k,      |S| = 2 + 43k,      |T| = 5k.',12.5)
eq(757,'n = |Q| + |S| + 22k = 3 + 78k.',13)
end()
head(3,'三个参数','02   偶距离、独立集和二分子图')
sub(117,'从 r 出发的距离分层')
data(132,[['层号','该层的顶点','k = 1'],['0','r','1'],['1','q','1'],['2','z，全部 a，以及 q 到 d、p 的中间点','8'],['3','d、p、u','7'],['4','d、p 的叶子，y、b、x，以及 p 到 t、x 的中间点','21'],['5','t、o、v','11'],['6','两条路的顶点，t、o 的叶子，以及 t、o 到路顶点的中间点','32']],[0,.115,.86],21,9.7)
y=para(326,'每个非起点都有前一层的邻点，且任意边至多跨一层。因此表中层号就是实际距离，图也连通。奇层正好是 Q 与 T，共 1 + 18k 个点。')
y=para(y+5,'对任意起点，Q 中每个点与自己的叶子构成一对，恰有一个是奇距离点。T 中各点的闭邻域两两不交，且避开前述所有点对。每个这样的闭邻域都有奇距离点。中心在奇层就取中心，在正偶层就取前驱，若为起点就取任一邻点。因此 M = 2 + 60k。')
sub(440,'最大独立集')
y=para(464,'S 与 T 的并集独立。任意独立集里，每个在并集之外的点都会排除 S 中一个不同的点。Q 中的点排除自己的叶子。全图至多取一个 a，它排除 z。每份至多取一个 b，它排除 y。每个 x 排除其与 p 之间的中间点，每个路顶点排除其与 t 之间的中间点。因此 α = 2 + 48k。')
sub(541,'最大诱导二分子图')
y=para(565,'取一个最大的诱导二分点集 B，同样大的集合中选包含 S 的点最多者。若 S 中有点遗漏，它在 B 中至多有两个邻点。叶子和中间点的度数保证这一点，z 与 y 的邻点各自形成团。必要时删除一个邻点，再加入遗漏的点，仍能二染色。由于 S 独立，这与最优选择矛盾。')
y=para(y+4,'于是公共团除 z 外只能再取一个点，每份的五点团除 y 外也只能再取一个。第 2 页图示的六点至多取四个。若 t、o 都缺，结论显然。否则 w 和 w′ 一旦同取就被迫同色，与它们相邻矛盾。若取了 w 或 w′ 之一，又取齐 p、t、o、x，中间点会迫使 x 与 o 同色，也矛盾。')
y=para(y+4,'所以 b 至多为 |S| + 1 + k + 5k + 16k = 3 + 65k。取 S、Q、T 和全部 x 即取等。把 q、d、p、t、x 涂为第一色。所有连到 o 的叶子和中间点也涂为第一色。其余所取顶点涂为第二色。')
assert y<790,y
end()
head(4,'局部引理','03   两条四点路的计数')
para(114,'只看一份构造。令 H 为两条路及三个标签点所诱导的 11 点图。选任意路顶点集 X 和任意标签点集 P。下图中横线表示路的边，细线表示与标签点的邻接关系。')
rect(l,159,w,133,gray)
for j in (0,1):
    cx=156+j*282
    pts=[(cx-81+54*i,244) for i in range(4)]
    for i in range(3):seg(*pts[i],*pts[i+1],ink,1.5)
    for i in [0,3]:seg(cx,185,*pts[i],jade,1.1)
    for i in [1,2]:seg(W/2,185,*pts[i],jade,1.1)
    for i,p in enumerate(pts):dot(*p,str(i))
    dot(cx,185,'v'+str(j),True,13)
    text(cx,278,'W'+str(j),10,'lb',ink,.5)
dot(W/2,185,'v2',True,13)
data(307,[['记号','定义'],['c','X 和 P 所诱导的子图的连通分量数，空图取 0'],['e','既不在 X 中、又没有邻点属于 X 或 P 的路顶点数'],['f','未入选但与 X 相邻的标签点数'],['s','与 X 相交的路的条数']],[0,.13],22,9.8)
eq(449,'|X| + c + e − f − s ≥ 3',16)
sub(481,'证明')
y=para(505,'对每条路 Wⱼ 单独考虑它的两个标签点 vⱼ 和 v₂。把相应的局部量记为 Xⱼ、cⱼ、eⱼ。令 hⱼ 表示本条路上是否选了点，fⱼ 表示私有标签 vⱼ 未选且本路选了端点，均用 0 或 1 表示。先证')
eq(554,'|Xⱼ| + cⱼ + eⱼ ≥ 2 + hⱼ + fⱼ.',13)
y=para(581,'未选路顶点时，每个标签点入选贡献一个分量，缺席则至少留下一个未被支配的路顶点。选了路顶点时，左边至少是 3。否则只能选了一个路顶点，且所选部分连通并支配全路。这时只能同时选它自己的标签点，而它总会漏掉另一个标签的某个点。')
y=para(y+4,'当 fⱼ = 1 时还要证明左边至少是 4。取一个已选端点。若只选这一个路顶点，则另一端未被支配。此时 v₂ 若入选就单成一个分量，若未入选则较远的内点也未被支配。若选两个路顶点且只有一个分量，第二个必与所取端点相邻，另一端仍未被支配。其余情形已足够。')
y=para(y+4,'两式相加。若 v₂ 入选，其所在分量多算一次。若 v₂ 未选，f 可能比两项 fⱼ 之和多 1。两项修正不会同时发生，所以合并最多损失 1，得到所需的下界 3。')
assert y<790,y
end()
head(5,'最大叶数','04   为什么至少要有 37 个内部顶点')
para(115,'令 D 是任意连通支配集，即它诱导连通子图，且每个外部顶点都有邻点属于 D。Q 中每个点都必须入选，否则它的叶子只能自己入选并成为孤点，而单片叶子无法支配全图。')
sub(170,'先移除 S，再计算连接成本')
y=para(196,'每份取 D 中的路顶点为 X、标签点为 P，沿用第 4 页记号。令 C 为从 D 中去掉 S 后的分量总数。逐个放回所选的 S 顶点。中间点每次至多减少一个分量，其他点的邻点已在团中或至多一个，不能减少分量。S 独立，故放回过程不改变这个判断。')
y=para(y+4,'每个未被局部支配的路顶点都需要一个单独的中间点来支配。这样的中间点只有一个入选的邻点，不能合并分量。以下 Σ 表示对 k 份求和，Σⱼ 表示在一份中对 j = 0、1 求和。')
eq(319,'|D ∩ S| ≥ C − 1 + Σ e.',13.3)
sub(354,'计算移除后的分量')
y=para(379,'从 Q 的孤立点开始。加入所选 a、b、x，各自附着在 q、d、o 上，不合并不同的 Q 点。每份再加入 X 与 P，增加 c 个分量。令 K 为所选 b 的标签集合，J 为所选 v 的标签集合。每对同时选中的 b 和 v 至多合并一次。')
y=para(y+3,'令 lⱼ 为 aⱼ 和两个对应的 x 中入选的个数，δⱼ 表示 uⱼ 是否入选。这三个点正是 uⱼ 的全部邻点。由连通性和支配性，lⱼ 至少为 1。加入 uⱼ 至多减少 lⱼ − 1 个分量。因此')
eq(493,'C ≥ |Q| + Σ (c − |K ∩ J| − Σⱼ δⱼ (lⱼ − 1)).',12.1)
eq(519,'|D| − |D ∩ S| = |Q| + Σ (|X| + |P| + |K| + Σⱼ (lⱼ + δⱼ)).',12.1)
y=para(550,'未选又没有邻点在 X 中的标签点只能由对应的 b 支配，故 |P| + |K| − |K ∩ J| ≥ 3 − f。另有 lⱼ + δⱼ − δⱼ (lⱼ − 1) 在 uⱼ 入选时等于 2，否则为 lⱼ。若未选 Wⱼ 上的点，两个 x 都必须入选，否则对应的 o 只能连向叶子和通向未选路顶点的中间点，无法到达其他 Q 点。故这一项在两个 j 上求和至少为 4 − s。')
eq(638,'|D| ≥ 2|Q| − 1 + Σ (|X| + c + e + 3 − f + 4 − s) ≥ 1 + 36k.',12.3)
sub(674,'取等与结论')
y=para(696,'选 Q、所有 qd、qp、pt、px 之间的中间点和所有 b、v、x，恰有 1 + 36k 个点。它们连通并支配其余顶点。任意生成树的内部顶点构成连通支配集，反过来可在该集合上取生成树，再把其余点分别挂成叶子。因此 L = 2 + 42k，代回便得原式右边比左边多 k。')
assert y<795,y
end()
head(6,'可复现性与出处','05   独立复核')
sub(122,'只用边表重算')
y=para(147,'主反例的边表 g81.edges 用 0 到 80 标记顶点，每行一条无向边，共 115 条。独立程序只读边表，逐点计算距离，以变量消元求最大独立集和最大诱导二分子图，再用精确枚举和连通分量合并求最小连通支配集。计算时不输入证明中的目标值。')
data(217,[['图','顶点','边','L','b','α','M','右减左'],['主反例','81','115','44','68','50','62','1'],['两份构造','159','232','86','133','98','122','2'],['较密版本','97','147','60','84','66','78','1'],['较密版本两份','191','296','118','165','130','154','2']],[0,.22,.335,.445,.535,.625,.72,.83],23,9.6)
para(357,'较密版本将每个路顶点额外通过两个新的中间点，与同一路另一组的 t 和 o 相连。它保留了发现反例时的较大构造。主定理只使用第 2 页定义的图族。')
sub(422,'Lean 核验范围')
y=para(446,'使用 Lean 4.36.0 标准库。三份边表已在 Lean 中证明一致。独立数和最大偶距离点数分别为 50 和 62。任意合法的部分二染色至多保留 68 个点。Tree.lean 证明满足六组树约束的内部顶点数至少为 37。最终定理证明这些条件与原式的数值要求不相容。')
y=para(y+5,'取生成树的内部点及其间的树边，就满足上述支配、边数、割和森林等约束。研究包中的 lean/README.md 给出了这一步的数学推导。证书采用独立的有限图编码，尚未接到 DeepMind 原题的 mathlib 定义。无限图族使用书面证明。')
rect(l,579,w,65,gray)
text(l+13,600,'在解压后的项目根目录运行',9.2,'bd',soft)
text(l+13,624,'python independent.py data/g81.edges',10.2,'lb',ink)
text(l+274,624,'python verify.py --full --lean',10.2,'lb',ink)
sub(680,'题面与研究背景')
links=[('University of Houston–Downtown  ·  Written on the Wall II, Conjecture 180, p. 105','https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=105'),('Google DeepMind  ·  Formal Conjectures, GraphConjecture180','https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture180/'),('YOUTH368  ·  wowii-180, research notes at commit 0eb0e419','https://github.com/YOUTH368/wowii-180/tree/0eb0e419730b97068c21e53f8f311d7088d338ef')]
for i,(label,url) in enumerate(links):
    y=707+i*21
    text(l,y,f'[{i+1}]   '+label,9.3,'latin',jade)
    doc.linkURL(url,(l,H-y-3,r,H-y+10),relative=0,thickness=0)
text(l,777,'本预稿由 AI 辅助完成。详细出处、代码、校验记录及证明边界见随附研究包。',8.5,'cn',soft)
end()
doc.save()
assert not bad,bad
