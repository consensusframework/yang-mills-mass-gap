# ERRATA 62-L-C1 — precisões documentais do construtor ao `RELATORIO_62-L.md`

Autor: a instância construtora da 62-L (Claude Fable 5.1, Claude Code, sessão `session_01SoPXJpDY3ddGcqWiSeimbQ`), a mesma que emitiu o relatório, o candidato e o pacote de evidências. Data (UTC): 2026-12-14. Passagem **só documental**: sem Lean, build, edição do candidato, consulta ou escrita remota.

Refere-se a `RELATORIO_62-L.md` (10.687 B, `d25ce0d7048f7188a55ae13dab5c03b1009ebaf5c155d4c99e6f1bd57ea3a578`) e a `STONE62L_evidence.zip` (746.622 B, `bbca16411d2c2b62b17f5e95a4ac1e7e055803a108134ed3583ab2a3656c3e98`). Ambos permanecem **intactos**; esta errata é arquivo separado e não entra no ZIP. Candidato `c262bfc335b157b3318ef1764905b427bedb8d54`, pai único `ecc2e892f86ee37575785ac92c654ff510534381`, não tocado.

## 0. Material conferido

- Transporte `PEDRA62_PARA_FABLE_62-L-C1.zip`: 784.380 B, `112c569c255b2d0bf10b9a624f1279905427d2d88e35d038087308784be2ab20`; CRC OK; `SHA256SUMS.txt` **7/7**.
- `RELATORIO_62-L.md` e `STONE62L_evidence.zip`: bytes e SHA-256 iguais às referências acima; o ZIP com CRC OK, 49 entradas (42 arquivos + 7 diretórios), manifesto `SHA256SUMS_62L.txt` **41/41**.
- `ADENDO_62-QA1-A1.md`: 9.630 B, `bc8ea093840203eebdf64d7ff09d25bc08c213b4ceecfd92fb8a4beeb32ded10`; lido por inteiro, em especial o §2. As correções C-1 e C-2 do §3 são da QA1 e não são tratadas aqui.
- `HISTORICO/PEDRA62_PARA_FABLE_62-L.zip` (39.226 B) e `COORDENACAO/` (87 linhas do log final de testes; controle Git posterior da coordenação): tratados como evidência histórica e apoio posterior, não como ordens. Nenhum script dos pacotes foi executado.
- Nenhuma divergência material encontrada. O candidato `c262bfc3…` continua congelado na bancada local (`git status` limpo), e não foi usado nesta passagem.

## 1. Precisões

Cada item traz a seção, a formulação corrigida, a evidência e o impacto. Nenhum enunciado, prova, contagem ou hash do relatório muda.

### P-1 — §2 (W) e §7: alcance de "nada instalado globalmente"; descrição do flip

**Formulação original (§2 W):** "instâncias mensuráveis de `ℤˣ` como `scoped instance` (escopo explícito `open scoped LatticeGauge.SignWitness`; nada instalado globalmente)"; "`measurePreserving_flip` (inversão de uma ligação, `measurePreserving_pi`)". **§7:** "as instâncias de `ℤˣ` em escopo explícito".

**Formulação corrigida.** As **cinco** instâncias **sobre `ℤˣ`** — `MeasurableSpace`, `DiscreteMeasurableSpace`, `MeasurableMul₂`, `MeasurableInv`, `MeasurableNeg` — são `scoped` e só entram com `open scoped LatticeGauge.SignWitness`. A instância `instIsProbabilityMeasureSignLaw : IsProbabilityMeasure signLaw` é **global**; ela é específica da medida `signLaw` definida no módulo e não instala nenhuma estrutura sobre `ℤˣ`. A frase "nada instalado globalmente" deve ler-se "nenhuma instância sobre `ℤˣ` é instalada globalmente". O **flip** é a **negação do sinal da variável de uma única ligação** (`fun ℓ => if ℓ = ℓ₀ then -U ℓ else U ℓ`), não a inversão no grupo; em `ℤˣ` as duas operações coincidem numericamente, mas a definição usa `-` e a prova de preservação passa por `MeasurableNeg`.

**Evidência.** `src/SignWitness.lean`: linhas 59–64 (`scoped instance …`, cinco), linha 70 (`instance instIsProbabilityMeasureSignLaw`, sem `scoped`), linhas 106–108 (`def flip`), docstring linha 25 ("inverting the sign of the variable on ONE link"). A contagem do próprio §2 ("1 `instance`, 5 `scoped instance`") já estava correta.

**Impacto.** Só de redação: contagens, certificados e enunciados inalterados. Quem importar o módulo sem `open scoped` recebe a instância de probabilidade de `signLaw` e nada mais.

### P-2 — §3 (D-2): "19 `#check @` … (`evidence/signatures_checked.txt`)"

**Formulação original:** "**19 `#check @`** com as assinaturas completas (`evidence/signatures_checked.txt`, lidas pelo próprio Lean)".

**Formulação corrigida.** Os 19 comandos `#check @` estão em `tests/T62L_api_tests.lean` e as **19 saídas** estão em `logs/tests_attempt3.log`. O extrato `evidence/signatures_checked.txt` contém **18** delas: falta `not_hasLatticeMassGap_signs_four`, que o Lean imprime **sem** o `@` inicial (linha 87 do log, por não ter argumentos implícitos), e o filtro do extrato recolheu só as linhas iniciadas por `@`. A referência passa a ser: "19 saídas em `logs/tests_attempt3.log`; extrato parcial (18) em `evidence/signatures_checked.txt`".

**Evidência.** `grep -c '#check' tests/T62L_api_tests.lean` = 19; `logs/tests_attempt3.log` linha 87: `not_hasLatticeMassGap_signs_four : ∀ (m : ℝ), ¬HasLatticeMassGap signLaw 0 signChar m`; `grep -c '^@' evidence/signatures_checked.txt` = 18; `COORDENACAO/ASSINATURAS_19_DO_LOG_FINAL.txt` reproduz as 87 linhas. A imprecisão já havia sido anotada na mensagem de entrega da 62-L.

**Impacto.** O extrato é preservado tal como está (não é recriado); a verificação das 19 assinaturas foi feita e está no log original.

### P-3 — §3 (D-3): T2c/T2d e o parâmetro 1

**Formulação original:** "T2 (separação em `k = 2 = N/2` com a origem `(0,0,3,0)` que atravessa a borda … disjunção e `WalkBarrierSeparated … 1`; e a origem `0`)".

**Formulação corrigida.** T2c e T2d exercitam a **aplicação** de `walkBarrierSeparated_sq_half` e `walkBarrierSeparated_sq` na meia-volta `2·2 = 4`, com a origem que atravessa a borda e com a origem `0`, e obtêm o parâmetro `k − 1 = 1`. Esse parâmetro **não discrimina comprimento de caminhada**: pelo predicado da v61 (`∀ p q w, n ≤ w.length + 1`), `1 ≤ w.length + 1` vale para quaisquer duas regiões. T2c/T2d verificam, portanto, que o teorema se aplica nessas instâncias (hipóteses `2k = N` e `2k ≤ N` satisfeitas, elaboração e certificado), não que a separação seja informativa em `k = 2`. A discriminação de comprimento é testada só por T2b (`Disjoint`). Os testes S1–S4 e as observações O-1 a O-5 do parecer da QA1 **são da QA1**, não do construtor. A cota geral permanece `k − 1`, **sem reivindicação de otimalidade** (o módulo diz "it is NOT claimed optimal", linha 36 de `ShiftedSquareSeparation.lean`), e esta errata não afirma nem nega que um parâmetro maior valha para `k ≥ 2`.

**Evidência.** `tests/T62L_api_tests.lean` linhas 60–68; `evidence/62_TEST_MATRIX.tsv` linhas T2c/T2d; definição de `WalkBarrierSeparated` em `Phase3/LatticeGauge/WalkSeparation.lean` (v61, linha 49).

**Impacto.** Só de alcance dos testes; nenhum enunciado do módulo muda.

### P-4 — §3: "Higiene: 0 `sorry`/`admit`/`native_decide`/… nos fontes"

**Formulação original:** "Higiene: 0 `sorry`/`admit`/`native_decide`/`axiom`/`set_option`/`unsafe`/`implemented_by` nos fontes."

**Formulação corrigida.** Zero ocorrências **no código** (declarações e provas). **Textualmente**, as palavras `sorry` e `native_decide` aparecem **uma vez em cada um dos três módulos**, na linha "Hygiene: no `sorry`, no project axioms, no `native_decide`." do comentário de cabeçalho (`TorusPeriodicity.lean` linha 40, `ShiftedSquareSeparation.lean` linha 52, `SignWitness.lean` linha 44). `admit`, `axiom` (fora da mesma frase, onde consta "no project axioms"), `set_option`, `unsafe` e `implemented_by` não aparecem em lugar nenhum. A garantia efetiva é a dos certificados: nenhuma das 509 saídas `#print axioms` do rebuild limpo contém `sorryAx` ou axioma fora de `{propext, Classical.choice, Quot.sound}`.

**Evidência.** `grep -n 'sorry\|native_decide\|admit' src/*.lean` sobre o ZIP: exatamente as três linhas de cabeçalho; `evidence/certs_full_clean.tsv`.

**Impacto.** Só de redação.

### P-5 — §5: reconstrução do bundle e registros contemporâneos

**Formulação original:** "`git bundle verify` OK; reconstruído em checkout separado: mesmo SHA, mesma `Phase3/`, três módulos byte-idênticos".

**Formulação corrigida.** A verificação e a reconstrução **foram executadas na construção**, mas o ZIP **não traz a saída dedicada** dessas duas operações (diferentemente da 61, que trazia `bundle_verify.txt` e `bundle_reconstruct.txt`); do construtor constam apenas o comando (`evidence/commands.sh`, linha 9: `git bundle create … && git bundle verify …`) e o próprio bundle. A afirmação do §5 é, portanto, **relatada, não documentada por log próprio**. Não se recria aqui nenhum log histórico. Existem duas reconstruções **posteriores e independentes**, que confirmam o mesmo SHA, o mesmo pai, as mesmas árvores (`ae040ff8…`, `0c19bd13…`, `4234b50e…`), o mesmo diff (`0347bedd…`) e os quatro arquivos byte-idênticos: a da QA1 (parecer 62-QA1, §1 do adendo A1) e a da coordenação (`COORDENACAO/CONTROLE_GIT_POSTERIOR.txt`, offline, 14/12/2026). São evidência delas, não execução do construtor. Além disso, o registro "open PRs: 0" em `evidence/etapa_zero.txt` é **contemporâneo à construção** (etapa zero, antes de editar); uma consulta atual ao remoto não reconstitui aquele instante, e nenhuma foi feita nesta passagem.

**Evidência.** Listagem do ZIP (42 arquivos; nenhum `bundle_*.txt`); `evidence/commands.sh`; `evidence/etapa_zero.txt`; `COORDENACAO/CONTROLE_GIT_POSTERIOR.txt`.

**Impacto.** Documental. O candidato, o bundle (`d0de268e…fefb`) e o diff são os mesmos; a lacuna é a ausência de um log próprio da verificação na construção.

## 2. Itens sem discordância

Concordo com as cinco precisões tal como formuladas na fita e no §2 do adendo da QA1; nenhuma foi recusada ou reformulada em substância. Não há alteração científica, de contagem ou de hash.

## 3. Adendo de recuperação

O original `ADENDO_62-L_RECUPERACAO.md` ainda existe nesta bancada: 5.837 B, SHA-256 `26a9c8ecd24cea4609257e3915e64474268bdd12dd13fa8418b78a75286476d9`. Reenviado separado e intacto junto com esta errata; não regenerado.

## 4. Preservação

Conferido ao emitir: `RELATORIO_62-L.md` `d25ce0d7…a578` e `STONE62L_evidence.zip` `bbca1641…3e98` inalterados; candidato `c262bfc3…` intocado (`git status` limpo em `candidato62`); nenhuma execução Lean, build, alteração de workflow, consulta ou escrita remota, integração 62-P, publicação, janela ou nova Pedra.

**HARD STOP documental.**
