# ERRATA 64-K-ADV-C1 — Precisões ao parecer adversarial da Pedra 64

**Documento retificado:** `RELATORIO_64-K-ADV.md` (34.793 bytes; SHA-256 `f538239c2ace43a67516c9d1cbe220c10651d60bb43cb2b5b181c2a4425b9e71`), **preservado byte a byte** — esta errata é documento separado; o parecer original não foi editado.
**Fita ativa:** `00_FITA_64-K-ADV-C1.md` (pacote `PEDRA64_PARA_KIMI_C1.zip`, SHA-256 `0357e34288e13bd39705d311e181ac977720d526e9f6710dd2245fd7abe66ddc`; fita SHA-256 `144df71be1f5575fe250ca388f0a42b37ce83ec857d4f72f105464a19d84e0ae`). Cinco pontos de coordenação.
**Alvo congelado:** C = `5c3ac0a7b9845ae575121fe7ce633053c8462c09`, pai único S = `509d79a3b75317bcdf9a197994815d8401d08571`.
**Data desta errata:** 2026-12-17, carimbos em **UTC+8** (mesmo dia e fuso da emissão independente).
**Modalidade:** segunda leitura dirigida; **sem execução Lean**; sem consulta a outro parecer. Uma única verificação externa: a fonte pública fixada da Mathlib na URL fornecida pelo próprio pacote (FONTES.md), conferida independentemente por mim — não é parecer de terceiro.

## 0. Custódia do pacote C1 (todas as verificações passaram)

1. **CRC:** `unzip -t` sem erros.
2. **Manifesto da raiz:** 17/17 itens OK; cobertura exata (18 arquivos = 17 listados + o próprio manifesto; nenhum não-listado).
3. **Identidades cruzadas:** `ORIGINAIS/RELATORIO_64-K-ADV.md` é byte-idêntico ao parecer entregue (SHA-256 `f538239c…`); `BASE_ORIGINAL/PEDRA64_PARA_KIMI.zip` tem o hash do pacote original (`3c8f5c5c…`); os cinco módulos de `REFERENCIAS/FONTES` e o `lakefile.toml` são byte-idênticos ao checkout de C (reconstruído do ZIP de custódia: `index-pack` → shallow em S → `bundle verify` OK → `bundle unbundle` → `checkout --detach C`); os cinco arquivos de `REFERENCIAS/base63` (Basic, SignWitness, SquareCorrelationLimit, TorusPeriodicity, Translation) são byte-idênticos aos blobs de S.
4. **Atribuição:** os exemplos adversariais (dois elos em §6 do parecer; primeiro sucesso em §9.3) são contribuições de leitura **minhas, externas a C** — nada nesta errata os atribui ao candidato.

## 1. Ponto 1 — layout de LEITURA/candidato; colapso em L = 1; comentário vs proposição (CONFIRMO E RETIFICO)

**1a. Layout (retificação factual ao meu §1.5).** Conferida a pasta original: `LEITURA/candidato/` contém **somente as cinco cópias .txt** dos módulos; o `lakefile.toml` existe em `FONTES/Phase3/` e no checkout, **não** em `LEITURA/candidato`. Meu §1.5 ("FONTES == LEITURA/candidato == checkout para os cinco módulos **e o lakefile**") está errado no alcance da última comparação. **Formulação correta:** para os cinco módulos, FONTES == LEITURA/candidato == checkout; para o lakefile, FONTES == checkout (duas cópias). Sem impacto: todas as comparações efetivamente feitas foram byte a byte e permanecem válidas.

**1b. Colapso em L = 1 (retificação de mecanismo aos meus §4.2 e §8.3).** A coordenação está correta. Em L = 1 colapsam os **sítios**; `qLink` **conserva a direção** (módulo I, l. 132). O quadrado 0–1 lê então **duas ligações orientadas distintas** — ℓ₀ = (origem, dir0) e ℓ₁ = (origem, dir1) — cada uma repetida: `fZ` lê `χ(U(ℓ₀) · U(ℓ₁) · U(ℓ₀)⁻¹ · U(ℓ₁)⁻¹)`, um **comutador**. Meu §4.2 ("pull 1 f lê todos os elos no mesmo elo") e meu §8.3 ("os quatro elos do quadrado colapsam") descrevem o mecanismo errado. **Formulação correta:** em L = 1, `fZ` é o caractere de um comutador; no modelo de sinais (grupo abeliano {±1}) o comutador é trivial e `fZ = χ(1) = 1` — a conclusão que usei (por isso `A_sign_zero` precisa de `2 ≤ L`, e `A_sign_sq` dispensa) permanece correta. **Não** afirmo que as quatro leituras são uma ligação só, **nem** que o comutador é sempre a identidade: em G não-abeliano `fZ` em L = 1 pode ser não-trivial, e nenhum teorema de C depende do colapso ser trivial.

**1c. Comentário l. 435 vs proposição l. 436–438 do módulo III (confirmado; achado novo sobre C, cosmético).** Verificado: o docstring de `IsLocal.Tf` diz "support translated by `−v`", mas a proposição prova `IsLocal (Tf v f) (s.image (fun l => (l.1 + v, l.2))) C` — translação por **+v**. A proposição é a correta: `T v U = fun l => U (l.1 + v, l.2)` (l. 355) e `Tf v f = fun U => f (T v U)` (l. 358), logo o suporte de `Tf v f` é `s` transladado por +v — e o próprio cabeçalho do módulo (l. 31) enuncia "+v", concordando com o código e com `fZ_add`. O comentário da l. 435 é o texto incorreto. Impacto: **nenhum** nas provas (comentários não compilam; `IsLocal.Tf` não é usada em nenhum outro ponto dos cinco módulos — grep no diretório só encontra o cabeçalho e o `#print axioms`). Registro como defeito cosmético de documentação em C; o candidato permanece preservado byte a byte.

**Impacto no veredito: nenhum.**

## 2. Ponto 2 — §6: quantificadores do contraexemplo; alcance da conclusão (CONFIRMO E RETIFICO)

**2a. Formalização dos quantificadores (adoto a formulação da coordenação, que subsume a minha).** Seja M₀ ∈ ℕ **qualquer** limiar proposto que dependa apenas de (modelo, n, C₀, ε), com ε < 1 e (n, C₀) ⊇ (2, 1). Tome **D = M₀ + 1** e o observável `f_D(U) = ρ(U(ℓ₀))·ρ(U(ℓ_D))`, `ℓ₀ = (0,dir0)`, `ℓ_D = ((D,0,0,0),dir0)`, no modelo de sinais a β = 0 (no regime). `f_D` é local com |s| = 2, C = 1 — admissível na classe. Em **M = D** (a diagonal: M | D), as imagens dos dois elos coincidem no toro e `A_M f_D = 1`. Na **cauda L > D**, nenhum L divide D (divisor de D é ≤ D), os elos projetados são distintos e independentes, `A_L f_D = 0` — logo `ω(f_D) = 0`. Portanto `|A_M f_D − ω f_D| = 1 > ε` com M > M₀: **nenhum limiar sem controle geométrico serve para essa classe**. (Minha versão fixava M₀ = D; a forma D = M₀ + 1 cobre todo M₀ natural e é a que aqui registro.)

**2b. Alcance da conclusão (retificação).** O que o argumento estabelece: **alguma** dependência de controle geométrico é irremovível nessa classe — nada mais. **Retiro** do §6 ("seu limiar é da forma necessária") e do §11 ("seu limiar tem a forma necessária") qualquer sugestão de necessidade, minimalidade ou otimalidade da forma exata `2(R+d)+2`: ela é a escolha **suficiente** da rota, sem prova de necessidade. A recentragem é livre (`ω_Tf`, com suas instâncias estruturais — ver item 3) e pode reduzir o d efetivo da apresentação; para esta família, porém, o suporte se estende por D, e o fenômeno de retorno em L | D persiste sob qualquer recentragem — coerente com a obstrução de periodicidade das Pedras 62–63.

**2c. Referência à 62 (retificação).** Retiro do §6 a menção a "parâmetro de separação **ótimo**" da Pedra 62: não há prova de otimalidade (a errata 63-C1 já havia fixado que otimalidade não era reivindicada nem provada). Fica: a rota usa o parâmetro da 62 como está; folgas eventuais são questão aberta, fora do escopo.

**2d. O que se preserva do §6.** O acerto central da passagem ao limite permanece: a versão **simétrica** `abs_A_sub_A_le'` (l. 143–150, via `le_total` + `abs_sub_comm`) é o que permite comparar os dois lados `m+1`, `n+1` **desde o limiar comum** `2(R+d)+2`, sem ordenar os índices — a reconstrução ε–Cauchy com módulo explícito e a ordem legítima de quantificadores (observável fixo antes de ε) ficam integralmente mantidas.

**Impacto no veredito: nenhum** — o teorema de C enuncia a cota suficiente; as retificações são ao meu comentário, não ao candidato.

## 3. Ponto 3 — §7.1 e O4: o mecanismo de `limUnder`; instâncias estruturais; suficiente ≠ necessário (CONFIRMO E RETIFICO)

**3a. O mecanismo (retificação factual, com verificação independente).** Meu §7.1 escreveu "o `Classical.choose` de um existencial falso" — **errado**. Na revisão fixada da Mathlib (`9837ca9d…`), `Mathlib/Topology/Defs/Filter.lean`, linhas 233–240, lidas por mim na fonte pública (a mesma URL indicada em FONTES.md):

```lean
noncomputable def lim [Nonempty X] (f : Filter X) : X :=
  Classical.epsilon fun x => f ≤ 𝓝 x

noncomputable def limUnder {α : Type*} [Nonempty X] (f : Filter α) (g : α → X) : X :=
  lim (f.map g)
```

A transcrição da coordenação confere palavra por palavra. O mecanismo é a escolha de Hilbert (`Classical.epsilon`) sobre o predicado de convergência `f ≤ 𝓝 x`, aplicado ao filtro imagem: se existe limite, `lim` devolve um deles; se não existe, devolve um termo arbitrário do tipo (não-vazio) — **sem escolher prova de existencial falso**. Consequência normativa, que adoto e que já orientava a disciplina do candidato: **sem demonstrar convergência, o valor da definição total não constitui evidência de limite**. Mantenho do §7.1 a distinção que importa e que o candidato respeita: teoremas incondicionais de ω são os prováveis por **igualdade de sequências** (`ω_congr` por `funext`; `ω_Tf` porque `A_L(Tf v f) = A_L f` em todo volume, logo os `Aseq` coincidem); teoremas sobre o **valor** carregam hipóteses que dão convergência via `tendsto_Aseq`. Igualdade de sequências ≠ conhecimento do valor.

**3b. Instâncias estruturais (retificação à minha tabela do §7.1).** Minha coluna "nenhuma" para `ω_congr`/`ω_Tf`/`ω_fZ_translate` é imprecisa: o que esses teoremas dispensam são as **hipóteses de regime e localidade** (hβ, mχ, hχabs, hsmall, IsLocal, caixa); as **instâncias estruturais permanecem**. Verificado nos fontes: a `section TranslationInvariance` declara `{G} [Group G] [MeasurableSpace G] (μm : Measure G) [SigmaFinite μm]` sem `omit` local — **`ω_Tf` retém `SigmaFinite μm`** (l. 423–433); `ω_fZ_translate` tem `omit [MeasurableMul₂ G] [MeasurableInv G] [IsProbabilityMeasure μm]` — logo **retém `SigmaFinite μm`** (módulo IV, l. 199–201). `ω_congr` omite as quatro instâncias de medida/multiplicação mas **requer igualdade pontual** `∀ U, f U = g U` (meu parecer já dizia "não apenas q.t.p." — mantido). E `restricted_g_eq` (módulo II, l. 254–262) dispensa a **mensurabilidade de χ** e as cotas de regime — como meu §5 registrou — mas retém as instâncias estruturais da `section Transport`: `[Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]`, `(μm) [SigmaFinite μm] [IsProbabilityMeasure μm]`, `[NeZero L] [NeZero M] [NeZero N]`. Formulação correta: "β, χ arbitrários" refere-se a hipóteses **analíticas**, não a instâncias.

**3c. Constantes (mantido).** O4 permanece como está: `ω_const`/`ω_one` são provados sob hβ, mχ, hχabs **sem hsmall** (convergência exata, sem comparação entre volumes) — a coordenação confirma e eu mantenho.

**3d. Suficiente não é necessário (retificação de tom).** Onde meu §7.2 escreveu "exige"/"deve ser" sobre as hipóteses de `A_add`/`ω_smul`, leia-se: **a rota apresentada usa essas hipóteses e elas são suficientes**; a necessidade estrita de cada uma não foi estabelecida — nem pelo candidato nem por mim. Exemplo concreto de folga: para `a = 0`, `ω_smul` seria provável sem convergência do fator, pois `0 • seq` é a sequência nula, que converge; o enunciado geral cobre os dois sinais por `Tendsto.const_mul`, que é a rota suficiente. Nenhuma correção a C decorre daqui.

**Impacto no veredito: nenhum.**

## 4. Ponto 4 — §§9.2–9.4: a σ-álgebra existe; separação explícita; exemplo ≠ teorema; projetividade (CONFIRMO E RETIFICO)

**4a. A estrutura mensurável já existe (retificação ao meu §9.2).** Escrevi que faltaria "mensurabilidade/σ-álgebra-alvo em Ω G (não construída)" — **errado**. `Ω G = ZLink → G` carrega a **estrutura mensurável produto** de Mathlib (`MeasurableSpace.pi`), declarada no cabeçalho do módulo I (l. 16) e usada em toda parte: `IsLocalEvent.measurable : MeasurableSet A` (módulo V, l. 96–99) só faz sentido nela. **Formulação correta:** o que falta para uma medida de Gibbs de volume infinito é **construir uma medida de probabilidade limite sobre essa estrutura já existente e provar que ela representa as médias** ω (mais a aditividade enumerável através de suportes variáveis) — não criar a σ-álgebra do zero.

**4b. A separação no exemplo do primeiro sucesso (explicitação pedida).** No modelo de sinais a β = 0, `B_n` = "o primeiro ρ = +1 da fila ocorre exatamente no elo ℓ_n" (falhas em ℓ₀…ℓ_{n−1}, sucesso em ℓ_n), com `ℓ_j = (j • e dir0, dir0)`. Cada `B_n` é local no seu próprio suporte finito `s_n = {ℓ₀,…,ℓ_n}` (cilindro finito, mensurável). Que **nenhum** suporte finito comum `s` serve: seja s finito qualquer e k o maior índice com ℓ_k ∈ s (k = −1 se vazio). Tome n > k, logo ℓ_n ∉ s. Construo duas configurações que **coincidem em todo s**: em ambas, ρ = −1 nos elos ℓ₀…ℓ_{n−1} (nos que pertencem a s — índices ≤ k — o valor é o mesmo por construção; os demais estão fora de s) e valores iguais nas demais coordenadas de s; diferem só em ℓ_n: U tem ρ(ℓ_n) = +1 e U′ tem ρ(ℓ_n) = −1. Então **U ∈ B_n** (primeiro sucesso em n) e **U′ ∉ B_n** (falha também em n). Como U e U′ concordam em s mas são separadas por B_n, `B_n` não é mensurável relativamente a s — `IsLocalEvent (B_n) s` falha. Como s era arbitrário, a hipótese `∀ n, IsLocalEvent (Bs n) s` de `hasSum_P_iUnion` é inatingível para esta família: "cada evento tem um suporte finito" ≠ "um único suporte finito para todos".

**4c. Exemplo não é teorema (precisão mantida e reforçada).** O cálculo `P_L(B_n) = 2^{−(n+1)}`, `Σ 2^{−(n+1)} = 1` é **meu, externo, no modelo particular** de elos independentes; mostra que a extensão desejada **valeria naquele modelo** — não prova nada geral. Minha conclusão registrada permanece: aditividade através de suportes variáveis é **não-provada, não falsa**; não infiro extensão geral do exemplo.

**4d. Sistema projetivo ≠ compatibilidade de leis limite (retificação de formulação ao meu §9.4).** Onde escrevi "consistência de Kolmogorov entre volumes", a formulação precisa é dupla e distinta: (i) os toros periódicos de tamanhos diferentes **não** formam um sistema projetivo exato (não há restrição canônica `Config L → Config M` — a projeção de ℤ⁴ para o toro não fatora entre toros); (ii) a consistência que uma extensão à Kolmogorov sobre ℤ⁴ exigiria é a **compatibilidade das leis limite ao restringir coordenadas** (marginais finito-dimensionais do funcional ω) — enunciado distinto de (i), e também não estabelecido em C. Meu texto os fundiu; fica registrada a separação.

**Impacto no veredito: nenhum** — as retificações são à delimitação de escopo do meu parecer; o enunciado e a prova de `hasSum_P_iUnion` em C permanecem corretos no próprio alcance (suporte comum).

## 5. Ponto 5 — §9.4: o que é `HasLatticeMassGap` (CONFIRMO E RETIFICO)

Meu §9.4 chamou `HasLatticeMassGap` de "enunciado espectral" — **errado**. Verificado nos fontes de S (base63, blobs byte-idênticos conferidos):

- `Translation.lean` (l. 171–186): `HasLatticeMassGap β χ m := 0 < m ∧ ∀ (x : Site N) (p : List Step) (d : Dir), ∃ Cc, ∀ k : ℕ, |truncatedCorrelation … (wilsonLoop χ U x p) (wilsonLoop χ ((translate d)^[k] U) x p)| ≤ Cc·exp(−m·k)` — um **predicado de decaimento** das correlações truncadas de Wilson loops para **todos os deslocamentos naturais em toro fixo** (quantifica x, p, d, k). O próprio comentário do módulo o marca como "THE OPEN TARGET … (NOT proved)".
- `TorusPeriodicity.lean` (l. 148–153): `hasLatticeMassGap_iff` — no toro, o predicado **equivale exatamente** a `0 < m ∧` anulação de **todas** as correlações conexas quantificadas (ida por voltas completas: a cota `Cc·exp(−m(k+jN)) → 0` com a correlação parada; volta com `Cc = 0`).

**Formulação correta da delimitação:** a cota da Pedra 64 para o **limite** (`3·e^{48/113}·e^{−(k−1)/2}`, família fixa de plaquetas ao longo de dir2, k ≥ 1 — eixo 5 do parecer) **não recupera** o predicado (que quantifica sobre todos os loops, posições, direções e deslocamentos num toro fixo, e cuja equivalência exata passa pela anulação de todas as correlações), **não prova um gap espectral** (que nem é o enunciado em pauta) e **não resolve o problema do contínuo**. A conclusão do meu §9.4 — o decaimento herdado não entrega o gap — permanece, com a descrição do predicado corrigida. A delicadeza por instância da errata 63-C1 (o predicado falha por instância, ex. variância 1 no modelo de sinais) é exatamente a do `hasLatticeMassGap_iff` acima — referência mantida, agora com a citação precisa.

**Impacto no veredito: nenhum.**

## 6. Síntese e veredito

| Ponto | Objeto no parecer | Decisão | Impacto em C |
|---|---|---|---|
| 1 | §1.5 (layout), §4.2/§8.3 (comutador em L = 1); l. 435 vs l. 436–438 | Confirmo e retifico; registro defeito cosmético de comentário em C | Nenhum |
| 2 | §6 (quantificadores; alcance; referência à 62) | Confirmo e retifico; preservo o acerto da versão simétrica | Nenhum |
| 3 | §7.1 (`Classical.epsilon`, instâncias), §7.2 (suficiente ≠ necessário), O4 | Confirmo e retifico; O4 mantido | Nenhum |
| 4 | §9.2 (σ-álgebra existe), §9.3 (separação explícita), §9.4 (projetividade) | Confirmo e retifico | Nenhum |
| 5 | §9.4 (`HasLatticeMassGap` é predicado de decaimento, não espectral) | Confirmo e retifico | Nenhum |

Os cinco pontos são precisões ao **meu parecer** (mecanismos, layout, livro-razão de hipóteses, formulações de escopo); nenhum toca uma prova de C. O único achado sobre o candidato é o comentário incorreto da l. 435 do módulo III — cosmético, sem efeito em compilação ou provas, com o código e o cabeçalho do próprio módulo corretos.

**Veredito sobre C: MANTIDO — PASS NO ESCOPO** para `5c3ac0a7b9845ae575121fe7ce633053c8462c09` (pai único `509d79a3b75317bcdf9a197994815d8401d08571`).

**Limitações desta errata:** sem execução Lean; as linhas e enunciados citados foram relidos nos fontes byte-verificados do pacote; a definição de `lim`/`limUnder` foi conferida independentemente na fonte pública fixada da Mathlib (URL de FONTES.md); nenhum parecer alheio consultado; exemplos adversariais são meus e não foram atribuídos a C; originais (parecer, scripts, tentativas, candidato) preservados byte a byte.

Bytes e SHA-256 desta errata registrados fora do arquivo, na mensagem de entrega.

**HARD STOP** — sem alterar o candidato ou o repositório; sem commit, push, PR, CI remoto, tag, publicação, contato com outros revisores ou Pedra 65. Só Ju recebe o retorno.
