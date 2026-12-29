# FreeAlt için işaret okumasından bağımsız örgülü bieşdeğerlik

## Ana sonuç

`SlideTheorem.lean` dosyasındaki `sharp_resolution`, depodaki her `A : BraidedGrayMonoid` girdisinden keskin bir `C` ve iki yönde örgülü monoidal bieşdeğerlik verisi hesaplar.

```lean
def sharp_resolution (A : BraidedGrayMonoid) : Σ C : StandardCrans4Tas, TwoSided A C :=
  ⟨sharp A,bothWays A⟩
```

Ad alanı `TriDHTT.CransPowers.Coherent.FreeAlt.Mixed.Slide`. Girdide `Read`, `Laws`, `Split`, `Compatible` ya da karar verilebilir eşitlik koşulu yok. Nesneler ve hücreler için depodaki küçük tipler kullanılıyor. Nesneler `List A.Obj`, oklar dönüşümlü örgü ve genel ok dizileri, paralel oklar arasındaki hücreler ise değerlendirilen oklar arasındaki gerçek hücreler.

| Kaynak | Sonuç |
|---|---|
| SlideNat, SlideIdle | İki kaydırmanın 2-hücre doğallığı ve birim yasaları |
| SlideCompose, SlideLaws | İki bileşim yasası |
| SlideCube | İki kaydırmanın Gray interchanger ile uyumu |
| SlideSharp | `braided` ve `sharp` kayıtları, iki kanonik altıgen ve karışık keskinlik |
| SlideResolution | `evaluation`, kelimelerden A'ya |
| SlideInclusion | `Include.inclusion`, A'dan tek harfli kelimelere |
| SlideTheorem | `bothWays`, `sharp_resolution`, `two_sided_resolution` ve iki somut sınama |
| SlideWitness | `dichotomy`, tek öz-örgüyü algılayan bir Koszul karşılaştırması altında olumsuz sonuçlarla genel varlığın birleşimi |

## İspatın ana fikri

Bir serbest ok p için `Chart p` bir hedef ok ve eval(p)'den bu oka bir izomorfizma tutar. İki ok bileştirildiğinde önce `eval_comp`, ardından iki izomorfizmanın yatay bileşkesi uygulanır. `align` üç okun iki parantezlenişinin aynı karşılaştırmayı verdiğini önceki karma birleşme ispatına indirger.

`Shows P Q u U`, u hücresinin P ve Q ile taşındığında U olarak kaydedildiğini ifade eder. Kayıt, hücreyi ve tüm sınırlarını tek elemanlı bir yüklemde tutar. `Shows.horizontal` ve `Shows.vertical` bu karşılaştırmaları birleştirir. `Shows.same` tersinir karşılaştırmayı sadeleştirerek özgün hücre eşitliğini geri verir. `GridPacking.lean` içindeki `Wire.Packed.faithful` bu kaydın birebirliğini ispatlayan yardımcı teoremdir.

`SlideMoves` kaydırmaları, A'nın kaydırmalarını `evalR_iso` ve bileşim izomorfizmalarıyla taşıyarak kurar. Bir bileşkeyi kaydırırken oluşan ek hücre `A.move₁_nat2` veya `A.move₂_nat2` ile `eval_comp` boyunca taşınır. Sonra A'nın bileşim yasası uygulanır. `cube` iki kaydırma sırasını `A.move_interchange` diyagramına geri götürür.

Değerlendirmede tensör karşılaştırması `foldObj_append` eşitliğinden gelir. Bileşim karşılaştırması `eval_comp` izomorfizmasının tersidir. Tek harfli kelimelere gömmede tensör karşılaştırması eşitlikten gelen bir okun kaldırılmasıdır. `SlideCompare` ve `SlideReturn` özgün kaydırma karelerini bu yönde de kullanır. İki yöndeki kayıtların alttaki psödofonktörleri tanımsal olarak eşleşir. Bu iki eşitliğin ispatı `rfl` olur.

## Somut kontroller

- `weighted_two_sided` ağırlıklı Four üzerinde hiçbir sadık işaret okumasının bulunmadığını, iki yönlü inşanın varlığını, ağırlık birin ileri ve geri dönüşte korunmasını, bileşim karşılaştırması ile genel ok interchanger'ının işaretinin true olduğunu ve örnek okun özdeşlikten farklı olduğunu birlikte kanıtlar.
- `four_two_sided` özgün Four hedefi için tek öz-örgünün geri çekildiğini ve kaldırılan üretecin tensör kuvvetlerinin birebirliğini doğrular.
- `dichotomy` herhangi bir hedefte Koszul karşılaştırmasının tek öz-örgü algılaması halinde sonlu nesneli ve her nesnenin kuvvetlerinin tekrar ettiği sunumları dışlar. Aynı hedef için kuvvetleri birebir bir üreteç taşıyan keskin sunum verir. Varlık inşası kendi başına bu algılama koşulunu kullanmaz.

## Kapsam

Sonuç `CransDichotomy/Bridge.lean` içindeki mevcut kayıtlar için tamdır. Bu dosyadaki alan listesi, baştaki açıklama metninden daha dardır.

- Satır 143–230 arasındaki `BraidedGrayMonoid` iki altıgen izomorfizması taşır. Kaydırma yasaları `move_interchange` ile biter. Altıgenlerin kendi doğallık ve daha yüksek uyum diyagramları ayrıca istenmez.
- Satır 474–629 arasındaki `StandardBraidedMonoidalBiequiv` içinde `a`, `lu`, `ru` ve `b` verileri ile `b_move₁`, `b_move₂` yasaları vardır. Altıgenlerin korunması, monoidal beşgen ve üçgen için ayrıca birer denklem bulunmaz.
- `TwoSided` iki yönün alttaki psödofonktörlerini eşleştirir. Alttaki bieşdeğerliğin birim ve eşbiriminin ayrıca örgülü monoidal dönüşümler oluşturduğunu ileri sürmez.

Bu ayrımlar yüzünden burada keyfî zayıf örgülü monoidal bikategoriler için genel Crans probleminin çözüldüğü iddia edilmiyor. Daha güçlü bir hedef için önce eksik diyagramların tiplerini yazmak ve mevcut yapı üzerinde bunları ayrıca doğrulamak gerekir.

## Yeniden üretim

Ek pakette 26 yeni Slide modülü ve önceki 52 yardımcı modül vardır. `SlideSharp.lean` içindeki birim kelimesi hesapları, deponun `FreeAltCrans4Tas.lean` dosyasından uyarlanmıştır. Önceki MixTransport ve MixResults de depodaki ok ispatlarından yararlanır. Yeni kaynaklar mevcut Lake projesinden ayrı tutuldu. Projeyi ve TriDHTT bağımlılığını yerel olarak gerektirir.

```sh
cd "/Users/bugraacemoglu/Downloads/crans-4tas-dichotomy-lean4"
unpack=$(mktemp -d)
unzip -q "/Users/bugraacemoglu/Documents/Codex/2026-12-26/you-are-a-research-mathematician-and/outputs/Crans-Slides.zip" -d "$unpack"
sh "$unpack/check.sh"
```

Betiğin yazdığı son yol yeni denetim kaydıdır. Betik önce ana projeyi ve Audit.lean dosyasını kontrol eder. Ek modülleri temiz bir geçici dizinde uyarıları hata sayarak derler. Son olarak birleşik içe aktarmayı, aksiyom çıktılarını, bağımlılık adlarını ve kaynak özetlerini kaydeder.

## Denetim özeti

Lean 4.34.1 kullanıldı. 65 işlik ana derleme başarılı oldu. Ana projenin CyclicFamily.lean dosyasında önceden var olan 30 kullanılmayan simp argümanı uyarısı görüldü. 78 ek modül uyarısız geçti. Ek kaynakların 7.596 satırının 1.692 satırı bu turda eklenen 26 Slide modülünde yer alıyor.

Birleşik kayıtta 258 farklı bildirim için 263 aksiyom çıktısı var. Bunlardan 52 farklı bildirim Slide ad alanına ait. Tüm çıktılarda aksiyomlar propext ve Quot.sound ile sınırlı. Kaynaklar yasaklı terimler bakımından tarandı. Denetim kaydında her kaynak için SHA-256 özeti bulunuyor.

Ek ad taraması, sharp_resolution ile başlayıp adında TriDHTT geçen tanımların tip ve erişilebilir gövdelerindeki sabitleri izledi. 2.028 bildirim içinde aranan kalıplara yalnızca yukarıda açıklanan Wire.Packed.faithful uydu. Bu yardımcı tanı, Lean tip ve aksiyom denetimlerine ek bilgi sağlar.
