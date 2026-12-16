# RELATÓRIO 64-QA1 — Auditoria independente do candidato local da Pedra 64

**Data (UTC):** 2026-12-16 (custódia 18:17Z; rebuild limpo 18:19–18:34Z; congelamento da primeira passagem 18:44:08Z; segunda passagem 18:44–18:50Z).
**Auditor:** QA1 com bancada Lean executável — modelo configurado `claude-fable-5-2`, sessão `session_01KpRqfAYRvBbhSFLQNwVLmV`. Construtor: Claude Fable 5.1 (outra sessão).
**Conhecimento prévio:** auditei as Pedras 60–63 nesta mesma bancada e conheço a história do projeto. **Esta auditoria não é cega.**
**Fita:** `00_FITA_64-QA1.md` da raiz de `PEDRA64_PARA_QA1.zip` (7.704.910 B, SHA-256 `766737fff16b6c5db9fea676d441177bb29211212927c65b034e9e226a753ef2`).
**Alvo:** C = `5c3ac0a7b9845ae575121fe7ce633053c8462c09`, pai único S = `509d79a3b75317bcdf9a197994815d8401d08571`.
**Ambiente:** Linux x86_64, 2 CPUs; Lean 4.15.0 (11651562caae), Lake 5.0.0; manifesto `c376bbe9…1227`; dependências copiadas das minhas bancadas anteriores (9/9 revisões conferidas com o manifesto); sem `lake update`; nenhum `.olean` do construtor usado; clone de auditoria com push desabilitado; testes fora da árvore rastreada (`environment.txt`).

## Veredito

| Eixo | Veredito |
|---|---|
| Custódia | **PASS NO ESCOPO** |
| Execução (rebuild, avisos, certidões, censo) | **PASS NO ESCOPO** |
| 1. Domínio e translações | **PASS NO ESCOPO** |
| 2. Janela | **PASS NO ESCOPO** |
| 3. Existência e uniformidade | **PASS NO ESCOPO** |
| 4. Funcional | **PASS NO ESCOPO** |
| 5. Quadrados | **PASS NO ESCOPO** |
| 6. Eventos | **PASS NO ESCOPO** |
| Segunda passagem (64-L, adendo 64-A-C1, testes entregues) | **PASS NO ESCOPO** |
| **Global** | **PASS NO ESCOPO** — nenhum achado bloqueante |

Achados: 0 bloqueantes; 3 limitações de escopo (L-1 a L-3); 4 imprecisões documentais ou menores (D-1 a D-4). Detalhe no §6.
O veredito não se apoia em contagens nem na aprovação do construtor: apoia-se no meu rebuild, na leitura integral dos cinco módulos e em testes próprios que falharam quando eu errei (5 execuções minhas reprovadas, preservadas).

## 1. Custódia (executado por mim)

- Transporte: 18 arquivos, CRC limpo, manifesto externo 17/17 sem autoinclusão (cobertura exata). ZIPs aninhados: 64-L 68/68, transporte 64-L 10/10 (`custody_package.txt`, `second_pass_custody.txt`).
- Remoto (somente leitura, 18:17Z): `refs/heads/main` = S; nenhuma ref `stone64*`; última tag `zenodo-v62` (não há tag v63 — o construtor registra a Release v63 como rascunho; observação editorial, fora do alvo).
- `BASE/base63.pack` reproduz S (árvores raiz `0923e85a…`, `Phase3` `f39cd2bf…`, `LatticeGauge` `0029b3a1…`), mesmo objeto de commit do remoto. Bundle: `verify` OK; C tem pai único S.
- Árvores de C: raiz `2f521175…`, `Phase3` `f20112d9…`, `LatticeGauge` `eb9e5128…`. Seis caminhos (5 A, 1 M), +1.797/−1, modos 100644; blobs iguais aos de `CUSTODIA.md`; `git diff --check` limpo; **diff reconstruído byte a byte idêntico** ao entregue; 130 módulos anteriores intactos; `lakefile.toml` +1/−1 com cinco globs ao fim (135 entradas = 135 arquivos, sem duplicatas); `fsck` limpo (`git_reconstruction.txt`, `diff_reconstruido.patch`).
- Assinatura: cabeçalho `gpgsig` **presente, não autenticado** (não há chave confiável nesta bancada). Presença não é autenticação.

## 2. Execução (executado por mim)

- `lake build` limpo (sem `.lake/build` prévio), exit 0, 936 s: **135 Built distintos, 0 Replayed, 0 linhas de erro, 0 `sorryAx`**, `Build completed successfully.` Manifesto idêntico antes das dependências, antes e depois do build.
- Avisos: **114 blocos** integrais; multiconjunto **igual** ao do baseline QA1-63, autenticado na própria árvore (`docs/audits/stone63/` 14/14; `QA1_63_evidence.zip` `0c46d7c1…e06d`, log interno `41423b64…9a4e`, byte-idêntico ao que entreguei na 63); **0 avisos nos cinco módulos** (`warnings_block_comparison.txt`, `baseline_authentication.txt`).
- Saídas de axiomas: **853** recompostas (171 multilinha, 17 "does not depend on any axioms", 5 nomes com apóstrofo, 25 com Unicode), 853 nomes distintos. **678 herdadas**: mesmos nomes, mesmo mapa nome→axiomas e mesma sequência ordenada por módulo que o baseline. **175 novas**: uma por declaração explícita (23/31/51/26/44), emitidas pelo módulo que declara, na ordem do fonte; conjuntos: trio completo 156, `{propext, Quot.sound}` 11, `{propext}` 1, vazio 7. Nenhum axioma fora de {propext, Classical.choice, Quot.sound} (`build_counts.txt`, `certs_full_build.tsv`).
- Censo pela convenção do README: **45.696 linhas, 2.370 linhas pela regex, 853 comandos em arquivo** (base 43.900 / 2.195 / 678). Três grandezas distintas: linhas casadas pela regex ≠ declarações elaboradas ≠ comandos `#print axioms`; nos cinco módulos coincidem em 175 porque não há `instance`/`scoped`/`private`; constantes geradas (8 projeções/construtores de `IsLocal` e `IsLocalEvent`, lemas de equação) não entram em nenhuma. Não somei testes, gerados nem passo de CI (`counts_readme_method.txt`).
- Higiene (leitor próprio, comentários removidos): nenhum `sorry`/`admit`/`axiom`/`native_decide`/`set_option`/`unsafe`/`instance`/`attribute`/`notation` em código; linhas `omit`: 0/1/8/3/1; imports conferidos (`hygiene.txt`). As ocorrências de `sorry`, `native_decide`, `set_option` estão só nos cabeçalhos (declaração de higiene).

## 3. Primeira passagem — os seis eixos

Li os cinco módulos integralmente (1.796 linhas). Testes próprios em `tests/` (`u0`–`u6`), compilados contra a API do candidato com os meus `.olean`; todos os teoremas próprios dependem só de subconjuntos do trio; sem `sorryAx` nos logs finais. Por declaração: **26 rederivadas, 79 aplicadas, 70 lidas** (`64_QA1_DECLARATION_MATRIX.tsv`; "rederivada" foi verificado mecanicamente: a prova própria não menciona o lema do candidato).

**Eixo 1 — Domínio e translações.** `IsLocal f s C` = mensurável, `0 ≤ C`, `|f| ≤ C`, dependência em `s` finito; `per L U = U ∘ qLink L`; `A L = gibbsExpectation (pull L f)`. Rederivado: `per ∘ translate` (U1_per_translate), `IsLocal.Tf` sem as instâncias de grupo (U1_isLocal_Tf), `A_Tf` para vetor de sinais mistos a partir só dos dois lemas geradores (U1_A_Tf_mixed), `ω_Tf` (U1_ω_Tf_own). Controles que podiam falhar: `modFin` em negativos; colisão no toro L = 2; `Tf v` lê em `l + v` e **não** em `l − v` (U1_Tf_support, U1_Tf_not_minus); o cast 4→5 **falha** antes da recentragem num elo de coordenada negativa e é exato depois (U1_cast_fails, U1_cast_recentred). `ω` é definição total (`limUnder`); `A_Tf` e `ω_Tf` são identidades para todo β, χ, f, v — verificadas a β = 7. Não é invariância de uma medida em volume infinito.

**Eixo 2 — Janela.** Recentragem por `a = R + d`, limiar `2(R+d)+2 ≤ M`, separação com parâmetro `R + 1`, cota `K64 C |s| · E R` com `K64 C n = 4·C·exp(8n/113)`. Rederivado: separação no limiar (L = 10, R = d = 2, suporte não centrado com extremo negativo (−2,2,−2,0)) sem `sL_separated`; cardinalidade; cota a um volume; **comparação triangular própria** entre M ≤ N sem `abs_A_sub_restricted_le` nem `abs_A_sub_A_le` (U2_compare). Controles: profundidade exatamente R+1 = 3 nos dois cantos; parâmetro 1 trivial; suporte vazio; a caixa inteira não é `Good`. A igualdade do funcional restrito (`restricted_g_eq`) vale para todo β, χ — é identidade formal; a cota exige o regime.

**Eixo 3 — Existência e uniformidade.** Rederivado de ponta a ponta: cauda → 0 (U3_tail), Cauchy, convergência, unicidade, cota de erro e **limiar uniforme** com a ordem `d, n, C₀, ε` fixados → um `M₀` → todo `f, s, C` da classe e todo `M ≥ M₀` (U3_M0). `d` faz parte da classe: nada é uniforme em diâmetro arbitrário — e isso é necessário, não só não provado: U5_obstruction mostra, no modelo de sinais, que **não existe** `M₀` uniforme na classe `|s| ≤ 8, C ≤ 1` sem cota de diâmetro. Consequência nova com aritmética exata: para `|s| ≤ 4`, `C ≤ 1`, suporte na caixa de raio 1 e todo `M ≥ 32`, `|A_M f − ω f| < 3/1000` (U3_class_bound). Duas apresentações do mesmo `f` (em `s` e em `t ⊇ s`) dão o mesmo número `ω f` e duas cotas válidas.

**Eixo 4 — Funcional.** Linear, positivo, normalizado, limitado e monótono sobre observáveis locais em caixas, no regime. Rederivado: aditividade a volume finito e no limite, monotonicidade; aplicado: `ω_smul`, `ω_const` (sem hipótese de β pequeno), `ω_one`, `ω_nonneg`, `abs_ω_le`. Consequências próprias: `0 ≤ ω(f·f)` e variância ≥ 0. Contraexemplo: `ω` **não** é multiplicativo (sinais: `ω(f)² = 0 ≠ 1 = ω(f²)`), logo não há reivindicação de homomorfismo escondida.

**Eixo 5 — Quadrados.** `fZ χ x` é local em `sqZ x`; `pull` de `fZ` é o laço quadrado no sítio projetado. Rederivado: pull-back, translação, identidade de correlação a volume finito, **limite = `cinf`** para `k ≥ 1`, variância dos sinais = 1. Controle de colisão: em `k = L` os dois quadrados coincidem no toro (U5_collide), por isso `1 ≤ k` e o limite em `L` são necessários. **Desafio opcional (feito):** o produto de dois quadrados de sinais a distância `k` tem média 0 em todo toro com `0 < k < L`, média 1 em `k = L`, limite 0 para todo `k ≥ 1` (U5_prod_zero, U5_prod_one, U5_prod_limit_zero), e a obstrução de uniformidade acima.

**Eixo 6 — Eventos.** `P A := ω (ind A)` por `rfl`; `ind` vale 0 ou 1. Rederivado: aditividade finita entre **dois suportes diferentes** (U6_additive, sem `P_union_disjoint`) e **continuidade em ∅** com a ordem ε → R (cauda, constantes da classe `C = 1`, `|s|` comuns à sequência) → **um** volume `L* = 2(R+d)+2` → convergência dominada nesse volume, com erro uniforme em `n` (U6_continuity, sem `tendsto_P_antitone_empty`). Consistência cilindro × refinamento: `P(A) = P(A∩B) + P(A∩Bᶜ)` por aditividade finita **e** por `hasSum_P_iUnion` no suporte comum `s ∪ t`; as duas rotas concordam (U6_consistency). Fronteira: cada cilindro de um elo é local no seu singleton, mas uma família injetiva infinita de elos **não tem** suporte finito comum (U6_no_common_support) — `∀ n, ∃ sₙ` não fornece a hipótese do teorema. Nos enunciados não há medida em `Ω`, extensão, DLR, unicidade, gap nem contínuo (0 ocorrências de `Measure (Ω …)` no código).

## 4. Erros meus na primeira passagem (preservados em `tests/attempts/`)

| Teste | Execuções | Causa (elaboração minha, alvo inalterado) |
|---|---:|---|
| u1, u2 | 2 | `decide` sobre `InBoxZ` (instância clássica não reduz); troquei por `norm_num` |
| u3 | 3 | implícitos `d` e depois `M` não determinados num `have` |
| u5 | 2 | `simp` não fechou o `if` de `SignWitness.flip`; troquei por `show` + `if_neg` |
| u0, u4, u6 | 1 | — |

Uma falha de elaboração não é refutação; nenhuma apontou defeito do candidato. Conclusões preliminares congeladas **antes** de abrir `SEGUNDA_PASSAGEM` (só hashes haviam sido calculados): `PRELIMINARY_CONCLUSIONS_first_pass.md`, SHA-256 `cb219474259b0dedc084efb1b0281e42611259e2721219af70a955a03cfa73d6`, 18:44:08Z, com os SHA-256 das fontes e logs próprios.

## 5. Segunda passagem

- **Originais e manifestos:** `ADENDO_64-A-C1.md` 10.045 B `df2bbf59…`; `RELATORIO_64-L.md` 9.538 B `c69421cd…`; `STONE64L_evidence.zip` 388.938 B `499b6dd9…d712` (68/68, cobertura exata); `PEDRA64_PARA_FABLE_64-L.zip` 3.934.609 B `70e6582f…` (10/10). Cópias internas (adendo, bundle, diff, cinco fontes, lakefile, transporte, controles) byte-idênticas às soltas e à árvore de C.
- **Promoção A → L:** comparei os corpos dos cinco fontes privados finais da 64-A com os módulos de C após a renomeação `S64 → LocalLimit`, sem cabeçalho, imports e comandos `#check`/`#print`: **0 linhas divergentes** nos cinco. A matriz A→L (175 linhas) concorda 175/175 com o meu inventário (módulo, linha, espécie), com as minhas certidões e com a linha real de cada `#print axioms`.
- **Testes entregues, reexecutados na minha bancada (não contam como testes meus):** `T64L_API` (36) e `T64L_API_G` (8): rc 0, 0 erros, 0 avisos. **Sonda: 227/227** = 175 do núcleo + 44 de teste + 8 gerados; log idêntico ao do construtor após normalizar o caminho; o mapa dos 175 coincide com o do meu build e os tipos impressos com os do meu `u0`. **17 inspeções: 17/17**, log idêntico, todas em subconjuntos do trio.
- **Cópias original × corrigida:** o `T64L_Projecoes.lean` original da coordenação reproduz aqui a falha declarada (1 erro, 2 avisos). A cópia corrigida difere em 2 linhas (ascrição de tipo `: ↥t`; binders `_ _`); `T64L_Extra` difere em 2 linhas `omit` e 1 binder. **Mudou só a elaboração; nenhum enunciado-alvo mudou.**
- **Log limpo do construtor com os meus scripts:** 135/0/0, 114 blocos (multiconjunto igual ao meu), 853 saídas iguais às minhas como multiconjunto; difere só a ordem dos módulos (paralelismo) e 1.332 linhas `Replayed` de dependências com seus avisos (cache por link simbólico, declarado no §6.1 do relatório L). Contagens e `compare_warnings.json` do construtor conferem com as minhas.
- **ADENDO_64-A-C1 × registros:** os três originais da 64-A têm os bytes e hashes citados; manifestos 88/88 e 9/9 (+3/3 aninhado). Ponto 1: a frase invertida está no relatório A, linhas 27–28; a linha 6 do manifesto do transporte lista o arquivo; a lista de não cobertos no log está vazia — **confirmado**. Ponto 2: tipos conferem com os que imprimi — confirmado. Ponto 3: lacunas de teste descritas corretamente; supridas por controles atribuídos à L. Ponto 4: `.time` contém só a mensagem do shell; `bench_build.log` 70 Replayed / 0 Built; diretórios do ZIP × nomes de bancada — confirmado. **Fonte da tentativa 1 do bloco A: ausente do pacote, como o adendo declara; "nada mais mudou" é lembrança do executor, não verificável por mim, e está registrada como tal** (`A_attempt1.log` mostra o erro em `S64A_Domain.lean:84:6`). Ponto 5: `MeasurableSingletonClass` ausente dos cinco módulos; nenhuma lei global — confirmado.
- A segunda passagem não alterou nenhuma conclusão preliminar.

## 6. Achados

**Bloqueantes:** nenhum.

**Limitações (escopo declarado, não defeitos):**
- **L-1** Aditividade enumerável e continuidade em ∅ só para sequências com **um** suporte finito comum; não há medida em `Ω`, nem extensão a suportes crescentes.
- **L-2** `ω` é total (`limUnder`); só tem significado onde a convergência está provada: observável local numa caixa, `0 ≤ β ≤ 1/40000`, `χ` mensurável, `|χ| ≤ 1`. A uniformidade de `M₀` é em `(d, n, C₀, ε)`; sem cota de diâmetro é falsa (U5_obstruction).
- **L-3** Da auditoria: 70 das 175 declarações foram apenas lidas (com tipo impresso), a maioria lemas auxiliares; assinatura não autenticada; bancada de 2 CPUs com cache de dependências reaproveitado.

**Imprecisões documentais / menores:**
- **D-1** `LocalExpectationLimit.lean:435`, docstring de `IsLocal.Tf`: "support translated by `−v`"; o enunciado, o cabeçalho do mesmo módulo (linha 31) e os testes (meus e do construtor) dão `+v`. Herdada do fonte da 64-A.
- **D-2** `IsLocal.Tf` carrega `[Group G] [MeasurableMul₂ G] [MeasurableInv G]` sem necessidade (versão própria sem elas compila).
- **D-3** `exists_M0` pede `0 ≤ C₀`, logicamente dispensável (U3_M0 não a usa: se `C₀ < 0` a classe é vazia).
- **D-4** Nomes públicos muito curtos em `LatticeGauge.LocalLimit` (`A`, `P`, `T`, `e`, `g`, `Ω`, `ω`): risco de colisão ao abrir o namespace.

Nenhum deles altera um enunciado ou uma prova. Não corrigi nada: o candidato permanece intacto.

## 7. Estado final

Worktree limpo em C (`git status` vazio); manifesto `c376bbe9…` inalterado; nenhum commit, amend, push, PR, CI, tag, Release, DOI ou Zenodo; originais do construtor intactos; parecer não repassado a outro revisor; Pedra 65 não iniciada. **HARD STOP em C.**

## 8. Entregáveis

`RELATORIO_64-QA1.md` (este), `64_QA1_DECLARATION_MATRIX.tsv` (175 linhas de dados), `64_QA1_TEST_MATRIX.tsv`, `QA1_64_evidence.zip` (manifesto interno `SHA256SUMS_64-QA1.txt`, cobertura exata, sem autoinclusão; contém cópias idênticas dos três arquivos soltos). Bytes e SHA-256 dos quatro: na mensagem de entrega, fora deles.
