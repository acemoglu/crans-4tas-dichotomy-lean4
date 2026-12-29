# Kelime modeli için yapıcı geri dönüş ve seçim engeli

Bu ek paket crans-4tas-dichotomy-lean4 projesinin CransDichotomy.GeneralWordCrans4Tas modülüne dayanır. İlk on modül önceki aşamadan gelir. Son sekiz modül bu çalışmada eklendi. Temel ad alanı `TriDHTT.CransPowers.Coherent`.

## Kapsam

A bir BraidedGrayMonoid, F bir okuma ve w bir Check.Laws A F kanıtı olsun. W(A) ile bu w için `WordBridge.model w` gösteriliyor. Okları işaretli yolların katı bölümünden gelen, nesneleri kelimeler olan belirli bir StandardCrans4Tas kullanılıyor. Örgülü monoidal bieşdeğerlik için projenin Bridge.StandardBraidedMonoidalBiequiv kaydı geçerlidir. Aşağıdaki engel W(A) hedefini sabit tutar. Başka bir keskin sunuma giden eşdeğerliği dışlamaz.

## Yapıcı sonuçlar

* WordForward.lean içinde `Forward.forward w` iki yönlü bir ters seçmeden tek harfli gömmeyi, her nesne için açık bir ön görüntü ve izomorfizmayı, homlarda tam sadakati, yerel esas örtenliği ve Bridge kaydındaki ileri örgülü verileri kurar. Yerel esas örtenlik varlık önermesidir. `upgrade` bir bieşdeğerlik sağlandığında bu alanları asıl kayda geri taşır. İki ek altıgen denklemi `forward_hex` içinde sadık koordinatlarda kontrol edilir.
* `Forward.balance` aşağı, yukarı, aşağı bileşimi ile karşılaştırma işaretlerini eşitler. Böylece `Compatible` ayrı bir hipotez olmaktan çıkar.
* WordFlatten.lean içinde `Flatten.stabilization w` sadece w ile W(A) ve W(W(A)) arasında bir StandardBraidedMonoidalBiequiv verir. İkinci bölümdeki dış faz iç faza eklenir. Konum silinince temsilciye bağlı olmayan bir iç bölüm oku elde edilir. `four_stabilization` mod 4 işaretinin korunduğunu gösterir.
* WordSearch.lean içinde `Search.resolution c w` ve `Search.resolution_laws` için c, A'nın ok ve hücrelerinin doğal sayılarla eksiksiz taramalarından ve verilen iki ok arasında istenen işaretli bir hücre bulunup bulunmadığına karar veren işlemden oluşur. Bölüm hakkında ön seçim verisi yoktur. `finiteCells` sonlu hücre listeleriyle bu kararı kendisi kurar. `Search.available` en az bir başarılı aday bulunduğunu kanıtlar. Arama iyi kurulu özyineleme ile biter. `cyclic_search` pozitif çift n için fazları ayarlanmış mod 2n ailesini kapsar. `four_search` mod 4 üzerinde aramayla elde edilmiş tersin gerçek interchanger işaretini koruduğunu doğrular.

## Seçim engeli

WordSetoid ve WordChoice her küçük denklik bağıntısı r için bir test modeli kurar. Oklar birim, sıfır ve X elemanlarının atomlarından oluşur. İki atomun çarpımı sıfırdır. Paralel atomlar arasında hücre bulunması r ile belirlenir. Test modelinin kendisi zaten keskindir.

WordDecorate ve WordOddChoice aynı deneyi tek öz-örgülü mod 4 hedefinde yapar. Her oka bir test bileşeni eklenir. Olası ek hücreler tek olduğundan ilk izdüşüm sadık kalır. `OddChoice.odd_witness` öz-örgünün derecesinin ve kendi interchanger işaretinin true olduğunu, ilgili hücrenin kanonik bir eşitlik hücresi olamayacağını verir.

Bu Aᵣ ailesi için aşağıdaki dört tipin boş olmaması birbirine denktir.

1. Her q : Quotient r için sınıfı q olan bir X elemanı seçen Section r.
2. Reverse.Split Aᵣ Fᵣ.
3. Aᵣ ile W(Aᵣ) arasındaki hom-bikategorilerin herhangi bir Biequivalence'ı.
4. Aᵣ ile W(Aᵣ) arasında StandardBraidedMonoidalBiequiv.

Ters çıkarımda ileri fonktör serbesttir. Bir atomun görüntüsünün işaret ve konumu bölümde sıfırlanır. Hücreyle bağlı görüntüler bu işlemden sonra eşittir. Ters fonktör ve birimin doğallığı, geri gelen okun aynı atom sınıfında kaldığını verir. Böylece gerçekten bir Section elde edilir.

`OddChoice.odd_gate` iki Boole atomunu tam olarak p doğru olduğunda özdeşleştirir. Yukarıdaki varlık önermelerinin her biri p ∨ ¬p ile eşdeğerdir. `odd_implies_em` genel bir varlık iddiasından dışlanmış orta ilkesini çıkarır. Bu bir koşullu sonuçtur. Lean içinde bir tutarsızlık ya da genel Crans probleminin olumsuz cevabı gösterilmez.

## Listeleme durumunda kesin sınır

`Boundary.Detector`, her f : Nat → Bool için Decidable (∃ n, f n = true) veren bir işlemdir. Bu, sınırlı her şeyi bilme ilkesinin (LPO) karar verisi taşıyan biçimidir. WordBoundary dosyasındaki üç eşdeğerlik, listelenmiş tüm modeller için tek bir Split, hom bieşdeğerliği veya örgülü bieşdeğerlik üretme yönteminin varlığının bu işlemin varlığına denk olduğunu gösterir. `OddChoice.odd_iff_detector` örgülü sonuç için yalnızca tek öz-örgülü örneklere kısıtlandığında bile aynı denkliği verir. Sadece noktasal varlık varsayılırsa `pointwise_implies_lpo` önermesel LPO sonucunu verir. Hiçbir karar ilkesi yeni bir aksiyom olarak eklenmez.

## Yeniden doğrulama

Lean 4.34.1 ile bağımlılıkları derlenmiş crans-4tas-dichotomy-lean4 kök dizininden çalıştırılır. o değişkenini çıkarılan arşivin dizinine ayarlayın.

```sh
set -e
o="/paketin/tam/yolu"
b=$(mktemp -d)
for m in WordBridge WordReverse SignedAdjunction WordTransport WordBiequivalence WordTensorator WordMoves WordBraided WordReadout WordLaws WordFlatten WordSetoid WordChoice WordForward WordSearch WordBoundary WordDecorate WordOddChoice; do
  cp "$o/$m.lean" "$b/$m.lean"
  LEAN_PATH="$b" lake env lean -DwarningAsError=true -R "$b" -o "$b/$m.olean" "$b/$m.lean"
done
```

Crans-Choice-audit.txt dosyası denetim çıktısını ve Lean kaynaklarının SHA-256 özetlerini içerir.
