# Crans 4-tas, Koszul işaretleri ve mod 4

## Öncelik değerlendirmesi

Taranan kaynaklarda, burada kullanılan karışık denklemden başlayıp **nesne olarak eşit tensör kuvvetlerinin üsleri mod 4'te eşittir** sonucunu bu genellikte ifade eden bir teorem bulamadım. Bu, bir öncelik belgesi sağlamaz. Özellikle işaret denklemlerinin farklı adlarla ele alınması ve yayımlanmamış sonuçlar yüzünden “ilk” iddiası riskli.

İki iddiayı ayırmak gerekiyor.

1. Çift mertebeli döngüsel grup üzerindeki parite karakterinin mod 4'e kalkması için mertebenin 4'e bölünmesi klasik. Gerçekten, bir üreteci tek bir kalana göndermek, bu kalanın mertebesi 4 olduğundan tam bu koşulu gerektirir. Kohomolojik versiyonu için [Hatcher, Algebraic Topology, Örnek 3.9](https://pi.math.cornell.edu/~hatcher/AT/ATch3.2.pdf#page=3) ve [Örnek 3.41](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf#page=67) karşılaştırılabilir. Hatcher’ın katsayıları Z/(2k) iken elde ettiği α² = kβ formülünün mod 2 indirgemesinde k'nın paritesi kalır.
2. Burada incelenen adım, bir **karışık örgü tutarlılığı denkleminden** bir aritmetik kısıtın zorunlu çıkmasıdır. Eski sonuçta üretecin öz-örgüsünün işareti tek olmalı. Yeni sonuçta iki dış nesnenin aynı kareye sahip olması ve üreteçle farklı geçiş işaretleri vermesi yeterli. Bu ikinci kriterin hipotezleri birinciden farklı. Birlikte daha çok örneği yakalıyorlar.

Tarama, Crans 4-tas / 4-teisi, doubly degenerate, sharpness, strictification, self-braiding, Gray monoid, tensor powers, periodicity, strict skeletal Picard 2-categories, k-invariants ve cyclic cup squares terimleriyle arXiv, MathOverflow, dergi ve üniversite metinlerinde yürütüldü. Farklı terminolojideki tüm sonuçların ya da her formalizasyonun tarandığı ileri sürülmüyor.

## Yakın çalışmalar

- [Gurski–Johnson–Osorno–Stephan, Stable Postnikov data of Picard 2-categories, Teorem 3.14 ve Sonuç 3.17](https://arxiv.org/pdf/1606.07032#page=16) sıkı ve iskeletsel Picard 2-kategorilerde Postnikov verisinin kısıtlandığını gösterir. Simetri ve tersinirlik yapıları ile sonuç farklı. Buradaki nesne eşitliği testi doğrudan bu teoremin ifadesinde yer almıyor.
- [Braunling, Braided categorical groups and strictifying associators](https://arxiv.org/abs/1911.00130) bir alt boyutta hem iskeletsel hem sıkı birleşmeli olabilmeyi kuadratik formun kutuplaşmasıyla inceler. Bu, sunuma bağlı sıkılık sorunları için önemli bir karşılaştırma.
- [Gurski, Loop spaces, and coherence for monoidal and braided monoidal bicategories, Sonuç 26 ve Teorem 27](https://arxiv.org/pdf/1102.0981#page=43) serbest durumda paralel 1-hücreler arasındaki izomorfizmanın tekliğini ve örgülü monoidal 2-kategoriye geçişi verir.
- [Miranda, Teorem 6.0.2](https://arxiv.org/pdf/2311.11403#page=43) sol Reidemeister verisini tüm nesnelerde, sağ veriyi her izomorfizma sınıfında uygun bir temsilci için özdeş yapar. Burada tüm nesneler için iki yönü aynı anda elde etmek kritik.
- [Bourke–Lobbia, Örnek 4.12, §4.2.5 ve Ek A](https://arxiv.org/pdf/2610.31448#page=21) Crans'ın 4-teisi ile iki tarafta sharp ve ilgili geçişleri izomorfizma olan yapıların ilişkisini açıklar. [MathOverflow'daki soru](https://mathoverflow.net/questions/513751/is-every-braided-monoidal-bicategory-equivalent-to-a-doubly-degenerate-4-tas-%C3%A0) çift dejenere durumu ele alıyor. Keyfî zayıf 4-kategoriler hakkındaki Crans varsayımı bundan daha geniş.

## Yeni kanıtın özü

Tüm işaretler F₂ içinde. Toplam XOR, çarpım AND anlamına geliyor. Yazımda ab nesne çarpımıdır. SquareData, iki değişkende toplamsal r ile aşağıdaki denklemi sağlayan h ve j'den oluşur.

    h(a,b,cd) + j(a,c,d) + j(b,c,d)
      = j(ab,c,d) + h(a,b,c) + h(a,b,d) + r(a,c)r(b,d).

x² = y² olsun. p(a) = r(x,a), q(a) = r(y,a) yazalım. a, b yerlerinde önce x, x ve sonra y, y kullanıp toplayınca j terimleri yok olur. H(a) = h(x,x,a) + h(y,y,a) için

    H(ab) + H(a) + H(b) = p(a)p(b) + q(a)q(b).

Şimdi χ = p + q ve t = H + pq alınır. Çarpım düzeltmesi iki çapraz terimi tam olarak ekler.

    t(ab) + t(a) + t(b) = χ(a)χ(b).

Bu, mod 4 toplamının elde bitidir. Dolayısıyla a ↦ χ(a) + 2t(a) tüm nesneler üzerinde toplamsaldır. Birim, değişme, birleşme, ters veya sadeleştirme kullanılmaz. Sütunlar için de iki ayrışmayı yer değiştirerek aynı sonuç çıkar. χ(v₁) = 1 ve vₘvₙ = vₘ₊ₙ ise vₘ = vₙ ancak m ≡ n (mod 4) olduğunda mümkündür.

**Keskin örnek.** X = Z/2 × Z/4 alınsın. r(a,b) ilk bileşen(a) ile ikinci bileşen(b)'nin paritesinin çarpımıdır. h(a,b,c) ilk bileşen(a) × ilk bileşen(b) × ikinci bileşenin yüksek biti(c), j = 0 alınır. x = (1,0) ve y = (0,0) aynı kareye sahiptir. vₙ = (0,n mod 4) için r(v₁,v₁) = 0 olduğu halde kaldırma vₙ üzerinde n mod 4 değerini verir. Bu örnekte yalnızca SquareData kurulmuştur.

**Tam ölçüt.** r(a,b) = p(a)q(b), p toplamsal ve p(x) = 1, p(y) = 0, x² = y² ise böyle bir SquareData bulunması, q'nun mod 4'e toplamsal kaldırılabilmesine denktir. Ters yönde kaldırmanın yüksek biti kullanılarak h yukarıdaki gibi tanımlanır. Bu ölçüt yalnızca söz konusu çarpım biçimi ve belirtilen hipotezler içindir.

## Genel soruya doğru

WordResolution, keyfî bir harf kümesinden hedefin nesnelerine verilen her fonksiyonu kelimelere genişletiyor. Her harf çiftinin geçiş paritesi ayrı tutuluyor. Bir karonun etiketi konumla öteleniyor. Birbirini kesmeyen iki bloğun konumları ayrık olduğu için ters sırada okunmalarının katkısı tam ağırlıklarının çarpımı. Bu sayede kanonik D,K ayrışmaları hedefteki karışık terimin aynısını üretiyor.

H = h + D, J = j + K yazılınca karışık terimler birbirini götürüyor. Tek harf çiftlerinde β = 0 sabitlenirse şu iki denklemin **ortak ve tek** çözümü kelime uzunluğunda özyinelemeyle kuruluyor.

    β(ab,c) = β(a,c) + β(b,c) + H(a,b,c)
    β(a,bc) = β(a,b) + β(a,c) + J(a,b,c)

WordSlides çözümü, geçişlerin iki uç noktasındaki β değerlerini ekleyerek altı doğallık denklemine ve örgü denklemine taşıyor. Dört elemanlı hedefte β([x],[x,x]) = 1 zorunlu. Bir sağ tensörleme örneğinde kaydırma işareti 0'dan 1'e geçiyor.

**Hâlâ gereken adım.** Check.Laws belirli, sadık ve normalize edilmiş işaret koordinatları istiyor. Sadıklık var olan paralel hücrelerin eşitliğini sınar. Verili bir işarette bir hücrenin varlığını sağlamaz. Genel bir örgülü monoidal bikategorinin bu koordinatlara sahip olması da beklenmiyor. Dolayısıyla bu modüller tüm hedefler için bir 4-tas veya bieşdeğerlik kurmuş olmuyor.

### Hücre düzeyine geçiş için sınanabilir öneri

1. Gurski'nin yarı sıkılaştırmasından sonra nesneleri kelime, okları iki tür etiketli adımın yolları olarak al. İlk tür yapısal blok örgüleri ve tersleri, ikinci tür hedefteki keyfî okların sol ve sağ bağlamları kaydedilmiş kopyaları olsun. Aynı değerlendirmeye sahip iki farklı türü ayır. Yollar arasındaki 2-hücreleri hedefteki değerlendirmeler arasında al.
2. Yolu ikinci tür adımlarda böl. Boş aralıklar dâhil her yapısal aralıkta yalnızca serbest örgülü modelden gelen yapısal izomorfizmaları kullan. Gurski'nin Sonuç 26'sını uygulamak için her karşılaştırmanın aynı serbest modele bağlam ve parantezlerle birlikte kalktığı gösterilmeli. Hedefteki bütün izomorfizmaları kullanmak tekliği bozabilir.
3. Bağlam ekleme ve yol bileşimi için kapalı, paralel okları tek olan bir alt grupoid elde edilirse [Mimram, Teorem 2.16](https://lmcs.episciences.org/16103/pdf#page=11) hom kategorisi bölümünün eşdeğerliğini verir. Bunun yapıcı uygulanması için temsilci seçimi veya seçim gerektirmeyen bir bölüm modeli ayrıca kurulmalı.
4. Kritik testler, uzunluk değiştiren keyfî bir okun iki yanına yapısal blok eklemek, bitişik yapısal aralıkların birleşmesi, boş kelime ve ters örgü iptalleridir. İnterchanger ve doğallık hücreleri bölüme inmeli, iki ayrışma da özdeş olmalı, yerel eşdeğerlik örgülü monoidal karşılaştırmaya yükseltilmeli. Bu son dört adım bir araştırma taslağıdır.

## Doğrulama

Bağımsız projenin kökünde, Lean 4.34.1 ile aşağıdaki hedefler doğrudan derlenebilir. Mevcut kök modül değiştirilmedi. Kaynak paketi mevcut CransDichotomy projesinin üzerine eklenmek üzere hazırlanmıştır ve bağımsız bir TriDHTT dağıtımı içermez.

    lake build CransDichotomy.WordSlides CransDichotomy.SquareLift
    lake env lean -DwarningAsError=true CransDichotomy/SquareLift.lean
    lake env lean -DwarningAsError=true CransDichotomy/WordResolution.lean
    lake env lean -DwarningAsError=true CransDichotomy/WordSlides.lean

Yeni üç modüldeki 21 bildirimin aksiyom dökümü en fazla propext ve Quot.sound içeriyor. Kaynakların anlamı ve literatürdeki tanımlarla örtüşmesi ayrı bir matematiksel değerlendirme gerektirir.

