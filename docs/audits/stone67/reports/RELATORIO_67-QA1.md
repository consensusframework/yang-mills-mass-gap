# RELATÓRIO 67-QA1 — Auditoria independente da Pedra 67 ("A memória das bordas")

**Para:** Ju (somente). **De:** QA1, instância auditora separada da construção, com bancada Lean própria.
**Fita:** `00_FITA_67-QA1.md` (raiz; única ativa). **Data:** 21/12/2026.
**Candidato:** C = `b30f4bce1e16bf94736ee27aa0087c5a0901e72a`, pai único S66 = `d0a907e83905381a95f6d43c9916cc1ea24b8d6d`.

**Veredito global: PASS NO ESCOPO.** Nenhuma falha de mérito. Três imprecisões de redação em C, quatro pontos de escopo e os limites desta auditoria estão na seção 8.

## 0. Declarações

- **Modelo e ambiente.** Modelo configurado nesta sessão: `claude-fable-5-2`. Linux x86_64, 2 CPUs, 7 GiB; Lean 4.15.0 (`11651562caae`), Lake 5.0.0. Sem remoto configurado, sem `lake update`, sem cache de artefatos do projeto, sem oleans do construtor nem do ensaio.
- **Exposição anterior.** Auditei as Pedras 60–66 e adendos nesta sessão. **Não é revisão cega**: objetivos, cabeçalhos e números de referência eram conhecidos.
- **Transporte desviado.** Em 21/12 o transporte de construção `PEDRA67_PARA_FABLE_67-L.zip` chegou a mim por engano, antes desta fita. Não o abri, extraí ou li, e avisei na hora. Depois do congelamento conferi que ele é byte-idêntico ao item de `SEGUNDA_PASSAGEM/`.
- **Horários UTC.** Custódia 12:05; build limpo 12:05:40–12:24:39; **congelamento 12:34:28** (`first_pass_freeze.txt`, 82 entradas, SHA-256 `5aaf8c8a38c99c4b50ca2fceda4c67c606df344c646f9123b8ffb90d9d11fd21`); **abertura da segunda passagem 12:34:35**. Antes disso os quatro itens só foram lidos como bytes dentro do arquivo, para o manifesto.
- **Somente leitura.** Nada foi alterado em C. Reparos só nos meus testes, com as tentativas preservadas.
- **Não feito.** Assinatura do commit presente, **não autenticada**. Fatos remotos do relatório 67-L apenas lidos. `reconstruir.py` e `conferir67.py` lidos, não executados; nenhum script arquivado de ambiente foi executado.

## 1. Identidade (PASS)

- Transporte: 11.678.804 B, SHA-256 `01c200879172f67a69903615f4ba6e902f294a06c5f6a77dee8dd7ce4866ecfa`; 19 entradas, CRC limpo, sem caminho inseguro nem link; manifesto 18/18 de cobertura exata.
- Reconstrução local sem remoto (rota manual do `RECONSTRUIR.md`): S66 pelo pack, C pelo bundle (verifica, exige S66). Pai único; árvores raiz `fda7be63…`, Phase3 `46445996…`, LatticeGauge `2bb69f71…`; `.github` e `docs` iguais em S66 e C. `fsck` limpo, árvore de trabalho limpa.
- **Sete caminhos**, +2.399/−1: seis adições 100644 (614/491/432/480/220/161 linhas) e uma linha do `lakefile.toml`. Diff binário completo **byte-idêntico** (143.742 B). Cópias de `FONTES/` iguais ao checkout. **146 módulos da base idênticos blob a blob.**
- `lakefile.toml`: os 146 globs anteriores como prefixo e os seis novos ao final, na ordem `WilsonCommonShare`, `WilsonLayerEstimate`, `WilsonBlockComparison`, `WilsonPinball`, `WilsonDLRUniqueness`, `WilsonSpatialCovariance`; sem duplicata.
- Referência de avisos autenticada em S66: `QA1_66_evidence.zip` `0de9cea8…1716`, igual à minha entrega, manifesto 131/131; log `7b8edfab…85b2`.

## 2. Execução própria (PASS)

- `lake build` em Phase3 a partir de cópia limpa: **exit 0, 1.139 s, 152 Built distintos, 0 Replayed, 0 erros, 0 `sorryAx`**. Dependências por link físico dos meus pacotes fixados (origem: bancada da 65/66); nove revisões reais iguais ao manifesto; manifesto `c376bbe9…1227` idêntico antes e depois.
- **Censo** (README, sobre os blobs de C): 152 módulos / **52.821** LF / **3.025** linhas de declaração / **1.509** comandos; 0 CR. Nos seis módulos a regex casa 220 linhas, iguais aos 220 nomes.
- **Avisos:** 114 blocos do projeto, multiconjunto de blocos completos igual à referência; **0 nos seis módulos novos**; 0 de dependências no meu log.
- **Leitor próprio:** 1.509 saídas, nomes distintos (197 multilinha, 28 vazias, 141 com Unicode, 12 com apóstrofo). **1.289 herdadas** iguais à referência em nome, módulo, `arquivo:linha:coluna`, ordem intramódulo e axiomas. **220 novas**, 73/41/35/49/16/6, cada uma uma vez, no módulo que a declara, na linha do seu comando, na ordem do fonte. Só subconjuntos do trio: 211 com o trio, 6 `{propext, Quot.sound}`, 1 `{propext}`, 2 vazias.
- **Opções e higiene** (código sem comentários): zero `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `attribute`, `instance`, `opaque`, `unsafe`, macros ou linter silenciado. Imports só de módulos do projeto. Uma opção de tática: `simp (config := {decide := true})` quatro vezes em `WilsonPinball` (linhas 136, 220, 228, 236).
- **Externo próprio** (`w0`): `#print axioms` e `#check @` dos 220 nomes, iguais ao build. Não somei testes nem comandos do CI.

## 3. Primeira passagem: testes próprios

Nove arquivos fora da árvore, contra os meus oleans: **80 teoremas, 7 definições, 2 abreviações (89 nomeados) e 23 exemplos anônimos**. Os 89 nomeados têm `#print axioms` e `#check @` individuais, todos em subconjuntos do trio; **14 deles são controles negativos matemáticos** (teoremas que fecharam e excluem uma leitura errada). Os exemplos elaboraram, sem constante a certificar.

**Tentativas.** Seis arquivos precisaram de segunda tentativa, todas por **falha de elaboração minha** (nomes de lema da Mathlib, anotação de tipo, variável fora de escopo, `decide` sobre conjunção, função-alvo de uma reescrita). Nenhum enunciado mudou. `w0`, `w5`, `w7` e `w8` fecharam na primeira. Nenhuma falha de elaboração foi contada como resultado negativo.

**Modalidade das 220 declarações**, uma por declaração: **10 rederivadas, 79 aplicadas, 10 só nomeadas em enunciados, 121 lidas.** Critérios na seção 7.

### Eixo 1 — Parcela comum: PASS
- **Risco:** sinal, normalizador ou integrabilidade errados em `α·P ≤ K`.
- **Rederivação** (`W1_share`, sem `α_P_le_K`, `P_mono`, `P_nonneg`): de `Z ≤ 1`, `exp(−12β) ≤ bW` e monotonia da integral de base; a integrabilidade vem de f mensurável com `0 ≤ f ≤ C` sobre medida de probabilidade.
- **Resto:** em constantes `R c = δ·c` exatamente, logo o teto `δ·C` é atingido. C = 0 dá 0; β = 0 dá `K = P` e `R = 0` sem hipótese de regime.
- **Sinais trocados** (negativos): `K ≤ α·P` e a versão com `exp(+12β)` falham para β > 0 já na constante 1.
- **De onde saem os números:** 12 = cota de `Hloc` (seis faces, cada uma ≤ 2); 18 = seis faces × três outros elos (exato para o elo testado); q = 18δ ≤ 216β; 216/40000 = 27/5000. Nenhuma divisão por δ. Fora do regime q < 1 não é automático: `q 1 ≥ 1`.

### Eixo 2 — Qual lei é comparada: PASS
- **Risco:** comparar a lei da configuração inteira; fator 2 escondido; soma de linha no conjunto errado.
- π não lê o valor antigo do próprio elo nem mudança fora da estrela (próprios).
- **Teto sem fator 2 por outra rota** (`W2_lower/compl/upper/gap`, sem `R_le` nem `abs_π_sub_le`): `α·m(D) ≤ π(D) = 1 − π(Dᶜ) ≤ α·m(D) + δ`.
- **Caso com efeito:** inverter o vizinho j muda π estritamente e dentro de δ. `c i j` é majorante: no exemplo o desvio real é **estritamente menor** que δ.
- **Soma:** sobre qualquer finito é ≤ q (candidato); sobre os 18 vizinhos do elo testado é **exatamente q**; `c` é simétrico.
- **Duas leituras no mesmo par de exteriores:** no elo sorteado, diferença zero; no exterior copiado, probabilidades 1 e 0. Mensurabilidade: D mensurável na primeira; o singleton `{U k}` mensurável na segunda.

### Eixo 3 — Camadas: PASS
- **Risco:** quantificador trocado em `Pair.step`; passo válido só para i ∉ t; orçamento que exija disjunção; uso oculto de q < 1.
- **Quantificadores:** em `Pair.step` o valor congelado vem depois de i e de f. Construí à mão um `Pair` de duas avaliações pontuais no conjunto onde as configurações coincidem (segunda alternativa); a primeira alternativa é exercida com `fixed_KΛ`.
- **Passo com i já em t** vale e o suporte não cresce. **r = 1 para um elo** sai de base + passo, sem `cap_layers`: é ali que entra `|N i| ≤ 18`.
- **Orçamento** refeito do zero; **sobreposição efetiva** exibida (os dois elos de `two` têm vizinhos comuns e um é vizinho do outro); nenhuma independência é usada.
- **Base vazia:** teste local em ∅ é constante. **r = 0:** só o teto trivial `C·|s|`, também em β = 0, e é atingido. **r = 1 e β = 0:** igualdade. Teste assinado custa o fator 2 (lido).
- **Uso efetivo de q < 1** (rastreio dos termos elaborados): `cap_layers` e `gap_le_of_abs` **não** o alcançam; ele entra só no limite r → ∞ da unicidade (`FixedOne.integral_eq`). `q ≤ q₀` entra só nas versões numéricas.

### Eixo 4 — Blocos: PASS
- **Risco:** ordem errada na absorção; congelamento dentro do bloco; região dirigida que conte elo de um só bloco; região ampliada.
- **Ordem:** `KΛ e (K (e x) f) = KΛ e f` (candidato, exige injetividade). A outra composição também dá o bloco, por razão trivial (próprio); nenhuma diz que o elo absorve o bloco.
- **Congelamento:** `KΛ_frozen` exige i fora do bloco; com i dentro a identidade é **falsa** (negativo próprio).
- **D2 concreto:** dois blocos não encaixados, exteriores arbitrários, teto q².
- **D3, quatro tipos de elo:** comum → ativo; fora de ambos com valores iguais → ativo; fora de ambos com valores diferentes → inativo; **em um só bloco → inativo mesmo com valores iguais**.
- **Região ampliada:** no fliperama r = 3 exigiria `k₀` ativo, e não é: perde-se a **hipótese**. Não testei se o teto q³ vale numericamente ali; condição suficiente não é validade do número.

### Eixo 5 — Geometria: PASS
- **Risco:** caixa que controle as duas extremidades; deslocamento tido por simétrico; limiar do toro da 66 importado.
- Uma camada por exaustão em elo de coordenadas negativas, sem `star_near`.
- **O deslocamento não é simétrico:** na direção do próprio elo a origem anda 0 ou +1; nas transversais, −1, 0 ou +1.
- **Borda:** origem na borda da caixa 1 tem vizinho fora dela; `inBox_grow` não melhora.
- **A caixa controla origens**, não extremidades. `inside 2 {i} = star i` (19 elos); `inside 0 = ∅`, `inside 1 s = s`; n = 0 dá a caixa de raio d.
- Os enunciados geométricos não têm L, toro nem `NeZero`.

### Eixo 6 — Fliperama: PASS
- **Risco:** campos obtidos por `simp` que esconda a geometria; quatro identidades atribuídas a uma só lei; sorteio conjunto trocado por duas atualizações.
- **Campos por lema próprio** (um vizinho invertido numa única face comum ⇒ campo 8): `d i Uj = 8`, `d j Vm = 8`, `d i Vm = 12`, `d k Up = 12`; e o campo de i na fibra do sorteio.
- **Identidade marginal refeita** (`W6_p_eq`, sem `p_eq` nem `KΛ_affine`).
- **Leis:** (p, v) são as duas marginais de **uma** lei conjunta (bloco sobre `Up`); (p′, v′) de **outra** (mesmo bloco sobre `Vm`). Em `Up`, p = v e `p·(1 − (a − b)) = b`.
- **Conjunto ≠ sequencial:** "primeiro i, depois j" dá `b + (a−b)·a`, **estritamente maior** que p para 0 < β ≤ 1/40000.
- **β:** `first_hit_strict` só pede β > 0 (aplicado em β = 1); a segunda batida pede o regime; igualdade em β = 0; estrita em β = 1/40000.
- **Alcance:** D2 só dá r = 1 (`star i ⊄ two`); D3 dá r = 2.

### Eixo 7 — Unicidade (alvo central): PASS
- **Risco:** circularidade — lei local, existência ou terceira medida entrando por um lema.
- **Prova própria** de μ = ν para duas probabilidades abstratas com `DLR`, em três passos:
  1. `W7_bridge`: a identidade DLR com o bloco unitário `one i` e **E = univ** dá `∫ K i f dμ = ∫ f dμ`;
  2. `W7_integral_eq`: estimativa de camadas com região ativa universal **para todo r**, depois r → ∞ (q < 1 obtido de q ≤ 216β);
  3. `W7_unique_own`: dos eventos locais à σ-álgebra pelo π-sistema da 65.
- **Rastreio do meu teorema:** não alcança `DLR.unique`, `FixedOne.unique`, `FixedOne.integral_eq`, `DLR.fixedOne`, `DLR.integral_KΛ`, `DLR.bind_eq`, `HasLocalLaw`, `muInf`, `lam`, `Code`, `StandardBorelSpace`.
- **Rastreio dos dois teoremas de C** (fecho por todo o projeto): `DLR.unique` e `FixedOne.unique` **não alcançam** `HasLocalLaw`, `HasLocalLaw.unique`, `muInf`, `lam`, `Code`, `StandardBorelSpace`, os teoremas de lei local nem os de existência. Controle do controle: a ferramenta encontra o que é usado (`cap_layers`, `q_lt_one`, `generateFrom_loc`). **Sem testemunha oculta.**
- **Existência, à parte:** a rota por código alcança `lam` e `Code` e **não** alcança `StandardBorelSpace` nem `muInf`; a boreliana alcança `muInf`.
- `DLR` quantifica blocos indexados por `ι : Type`; `Unit`, `Fin 2` e subtipos de finsets estão cobertos (exemplos).

### Eixo 8 — Covariância: PASS
- **Risco:** lei local usada em mais lugares do que o texto diz; fator perdido; teto que pague o exterior; disjunção decorativa.
- **Argumento refeito** (`W8_cov_own`, sem `cov_core`, `cov_le_*`, `KΛ_sub_integral_*`, `fixed_hasLocalLaw`), com **três usos nomeados** da lei local: (1) probabilidade; (2) invariância de um elo, para comparar μ com o núcleo do bloco; (3) retirada do fator exterior. Bloco efetivo: `blockOf (inside r s)`.
- Fatores 1 (f ≥ 0, eventos) e 2 (assinado); r = 0 aceito; **suporte exterior de qualquer tamanho não entra no teto**.
- **Sobreposição proibida:** com t = s = {i} e β = 0 a conclusão é **falsa** (covariância 1/4, teto 0). A disjunção não é decorativa.
- **Correspondência de textos:** o cabeçalho descreve os três usos; o comentário interior do mesmo módulo diz outra coisa (D-1).

### Desafio opcional — fechado
Modelo de sinais, bloco `two` sobre `Up`, A = "i sai +", B = "j sai +", com a própria lei normalizada `KΛ`:
- `P(A∩B) = pK β 12 · P(B)` (`W9_joint`);
- `P(A∩B) − P(A)·P(B) = v·(pK β 12 − v)`, v a marginal comum (`W9_cov_formula`);
- **estritamente positiva para 0 < β ≤ 1/40000** (`W9_positive`), inclusive em β = 1/40000;
- **zero em β = 0**: 1/4 = 1/2 · 1/2 (`W9_zero`, `W9_zero_values`).

Usa o evento conjunto, não pesos brutos. Resultado privado da QA1, fora de C; apoia-se em `p_eq`/`v_eq` do candidato. Para β > 1/40000 nada foi obtido.

## 4. Segunda passagem

- **Cadeia de custódia, sem omissão:** L 70/70 + controles 6/6; transporte L 9/9; A 168/168 + 72/72; transporte A 14/14 + 3/3; CRC limpo em todos. Bundle, diff, sete arquivos e controles da coordenação idênticos às cópias e ao meu checkout.
- **Promoção das oito fontes em seis módulos** (leitor próprio): 220 nomes na mesma ordem; **220/220 blocos de declaração byte-idênticos**; registros, escopos e corpos iguais. As 30 linhas diferentes são só títulos dos comentários de módulo e a remoção de "Private essay on top of S66". Cabeçalhos, imports e rodapé são da L.
- **Tipos:** meu log da sonda é **byte-idêntico** ao log limpo do integrador da A (190.899 B) e ao do construtor.
- **As duas matrizes:** 220 linhas cada; tipos, espécies e axiomas iguais aos meus em 220/220. **A coluna `module_line` significa coisas diferentes:** linha da **inspeção** em `MATRIZ_DECLARACOES_67L.tsv` e linha da **declaração** em `COMPARACAO_A_L.tsv`. `source_line` coincide nas duas e aponta a declaração na fonte da A. `DIRECTED_CERTS.tsv` usa a linha da inspeção, na ordem de conclusão do build dirigido; comparei por módulo.
- **Logs do construtor com os meus leitores:** rebuild limpo 152 Built / 0 Replayed do projeto, 1.332 Replayed de dependências à parte, 1.509 certidões com o mesmo multiconjunto do meu build, 114 blocos iguais. Dirigido: 6 Built, 1.418 Replayed (86 do projeto), 220 certidões nos seis iguais às minhas.
- **Controles reproduzidos em área privada com os meus oleans:**
  - `T67L_Tests`: rc=0; difere do `W67_Tests` da A só nos imports.
  - Sonda: rc=0, **299 = 220 + 67 + 12** (os 12 são construtores e projeções de `Lin`, `Fixed`, `Pair`), todos no trio.
  - Pontes **original**: rc=1, 5 erros — **falhou no Lean**: `hλ` não é identificador porque `λ` é reservado; são 2 erros de sintaxe e 3 metas não resolvidas em consequência; P2 e P3 ficam com `sorryAx`.
  - **Cópia 2** (`hλ → hlam`, seis linhas, só P2 e P3): rc=0, 9 no trio — passou no Lean e **falhou no leitor** da coordenação por formato (`#check` imprime nome curto dentro do namespace; a certidão, o completo). Conferi isso no código do leitor.
  - **Cópia 3** (inspeções depois do `end`): rc=0; enunciados e provas idênticos aos da cópia 2.
  - Meus cinco logs coincidem com os do construtor após normalizar caminho.
- **P1–P3 contra E e F:** P1 é unicidade mista (`FixedOne` contra `DLR`), sem existência. **P2 usa existência**: `FixedOne → DLR` passa pela testemunha `lam` sob `Code`. P3 estende F a qualquer `DLR` identificando-a com `lam` sob `Code`. Nenhuma está em C.
- **P4–P6:** P4 vale para todo exterior U e todo bloco `t ⊇ inside r s`, com μ apenas `FixedOne`. P5 admite sequências arbitrárias de blocos (sem monotonia) e de exteriores. **P6:** a σ-álgebra de E é `extσ (blockOf t)` — fixei em teste próprio (E só mensurável no ambiente é rejeitado); o fator é a massa `μ E` multiplicando o teto, sem divisão; **caso nulo:** μ E = 0 dá μ(E∩B) = 0 com teto 0.
- **P7–P9:** P7 é **falha da hipótese** em r = 3, não da desigualdade numérica (coincide com meu eixo 4, feito antes). P8 é **valor exato**: 1/2 e 1/2 em β = 0. P9 é **identidade exata** `p − p′ = x(x·p + y(1 − p′))`; a desigualdade estrita vem dela com positividade.
- **Adendo 67-A-C1, cinco respostas:**
  - *aritmética reproduzível* (refiz): 107/108/83/25, 2.347 = 1.916 + 431 LF, 287 e 299 nomes, `int1` prefixo do limpo, 4 Built / 104 Replayed / 1.332, 29 diretórios com 17 rc=0 e 12 rc=1;
  - *observação direta:* a mudança ∧ → ∩ entre D1_Block e D2_Block, e as hipóteses de β no fliperama;
  - *relato de procedência* (lido, não reproduzível): a origem do `107` como saída de `grep -c`, e os horários das releituras remotas;
  - *hipótese/redação:* as precisões do grupo 3 estão nos cabeçalhos de C, mas não no comentário interior (D-1).

A segunda passagem não alterou nenhuma conclusão congelada.

## 5. O que está fora de C

Os 67 testes da A, a sonda, as nove pontes P1–P9, os meus 89 resultados e o desafio opcional. Nada disso deve ser atribuído ao candidato.

## 6. Delimitação

C prova, sob `Regime β χ` (0 ≤ β ≤ 1/40000, χ mensurável, |χ| ≤ 1) e as instâncias de cada enunciado: uma estimativa **espacial** por camadas de incidência em plaquetas; a comparação de núcleos de bloco para exteriores arbitrários; no máximo uma probabilidade DLR, sem hipótese de existência; exatamente uma pelas duas rotas da 65/66; uma cota de covariância para medidas com a lei local. **Não é** dinâmica, tempo de mistura, gap espectral nem limite contínuo, e não concluo nenhum deles. Nada para duas especificações diferentes nem fora do regime. `HasLatticeMassGap` intocado.

## 7. Critérios da matriz de declarações

Uma modalidade por declaração, por prioridade:
1. **rederivada** — um teorema próprio nomeado prova o mesmo enunciado (ou seu conteúdo) e, pelo rastreio, não alcança a declaração do candidato. São 10: `α_P_le_K`, `abs_π_sub_le`, `budget`, `Flip.d_i_Uj`, `Flip.d_i_Vm`, `Flip.d_i_updF_Up`, `Flip.p_eq`, `DLR.fixedOne`, `DLR.unique`, `cov_le_of_abs`.
2. **aplicada** — teorema de C num termo de prova de resultado próprio nomeado, ou termo de prova de exemplo próprio (15 casos só por exemplo, conferidos um a um); definição ou estrutura construída, destruída ou desdobrada explicitamente em prova própria.
3. **só no tipo** — definição ou estrutura apenas nomeada em enunciados ou termos próprios (10: `N`, `R`, `grow`, `inside`, `Cap`, `blockOf`, `directed`, `Flip.k₀`, `Flip.Up`, `DLR`).
4. **lida** — as demais 121.

Limite do critério: todo nome do enunciado aparece também no termo de prova, então "só no tipo" não se lê dos termos; para definições o critério é por espécie. Desdobramento por `rfl`, `show` ou `decide` não deixa rastro e não é detectado.

## 8. Achados

**Falhas de mérito:** nenhuma.

**Imprecisões de redação em C**
- **D-1.** `WilsonSpatialCovariance.lean:45`, comentário interior: "`HasLocalLaw μ` enters only through the 66 lemma that pulls `g` out". O cabeçalho do mesmo módulo e os termos elaborados mostram três usos (`cov_le_of_abs` alcança `fixed_hasLocalLaw`, `integral_eq_integral_K`, `integral_mul_eq_integral_mul_KΛ` e a probabilidade). É a frase que o adendo retirou no grupo 3; ficou no comentário porque veio idêntica da fonte da A. O relatório 67-L diz que as precisões foram incorporadas: foram, nos cabeçalhos.
- **D-2.** `WilsonSpatialCovariance.lean:25`: "the second entry of `HasLocalLaw`". `HasLocalLaw` é uma proposição única, não uma estrutura com campos; lê-se melhor como "segundo uso".
- **D-3.** Docstrings e comentários interiores dizem "positive" onde o zero é admitido (`Lin`, "Meta C (positive tests)", `FixedOne`, `DLR.integral_KΛ`), enquanto os cabeçalhos dizem "nonnegative"; e "Meta C" no interior contra "Goal C" no cabeçalho de `WilsonLayerEstimate`.

**Escopo**
- **E-1.** `K_i_Vm_eq_Up` traz `0 ≤ β ≤ 1/40000`, mas a igualdade vale para todo β (os dois lados são `pK β 12`). Suficiente, não necessária.
- **E-2.** `|N i| = 18` exato só em exemplos; o núcleo usa `≤ 18`. O construtor declara.
- **E-3.** Relatório 67-L §3: "5 erros, todos de sintaxe". São 2 de sintaxe e 3 consequentes.
- **E-4.** A coluna `module_line` tem dois significados nas duas matrizes do construtor.

**Observações**
- O-1. Quatro `simp (config := {decide := true})` em `WilsonPinball`.
- O-2. A rota boreliana de existência alcança `Code` nos termos (pela 65); a rota por código não alcança Borel.
- O-3. README em C idêntico ao de S66; cabeçalhos sem identificador de modelo, como na 66.

**Limites desta auditoria**
- 121 declarações só lidas; entre elas `cap_layers`, `pair_directed`, `fixed_ker`, `cov_core`, `p'_eq`, `v'_eq`, `marginals_lt`.
- As rederivações dos eixos 7 e 8 seguem a mesma rota matemática do candidato, com as mesmas ferramentas da Mathlib; a independência é de escrita e de dependências, não de método.
- Meus negativos são instâncias (modelo de sinais, um elo, uma caixa): mostram que hipóteses são usadas, não que são mínimas.
- O rastreador segue constantes em tipos e valores; não mede quanto de um enunciado foi exercitado.
- Igualdade de tipos A/L é textual.
- **Erro meu:** a matriz de testes congelada saiu com a célula de axiomas quebrada em três linhas em 5 registros. O congelado ficou intacto; a matriz final corrige só isso e acrescenta 6 linhas da segunda passagem (`test_matrix_final_delta.txt`).

## 9. Veredito por eixo

| Eixo | Veredito |
|---|---|
| Identidade e reconstrução | PASS |
| Build, censo, avisos, certidões | PASS |
| 1 Parcela comum | PASS |
| 2 Qual lei é comparada | PASS |
| 3 Camadas | PASS |
| 4 Blocos | PASS |
| 5 Geometria | PASS |
| 6 Fliperama | PASS |
| 7 Unicidade | PASS |
| 8 Covariância | PASS |
| Desafio opcional | fechado (não condiciona) |
| Segunda passagem | PASS |
| **Global** | **PASS NO ESCOPO** |

## 10. Entregáveis

`RELATORIO_67-QA1.md`; `67_QA1_DECLARATION_MATRIX.tsv` (220 linhas de dados); `67_QA1_TEST_MATRIX.tsv` (112 itens próprios da primeira passagem + 6 linhas da segunda, das quais 5 são reproduções marcadas como não próprias); `QA1_67_evidence.zip` (cópias idênticas dos três avulsos, logs brutos e rc, scripts, custódia e Git, fontes e tentativas, congelamento, deltas e controles da segunda passagem; manifesto `SHA256SUMS_67-QA1.txt` de cobertura exata, sem autoinclusão). Bytes e SHA-256 na mensagem.

**HARD STOP em C.** Nenhuma alteração do candidato, commit, publicação, push, PR, CI, workflow, tag, Release, DOI, Zenodo ou repasse; Pedra 68 não iniciada. Devolvido apenas a Ju.
