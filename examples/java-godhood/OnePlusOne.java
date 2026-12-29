import java.lang.classfile.ClassFile;
import java.lang.classfile.Instruction;
import java.lang.classfile.Opcode;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayDeque;
import java.util.List;

public class OnePlusOne {
    // 参数留到调用时再给，否则 javac 会抢先算完。
    static int plusOne(int x) {
        return x + 1;
    }

    // 操作数栈上只放 Accord 表达式。真正的加法交给 Accord 的 GC 宏。
    static String translate(List<Opcode> code) {
        var stack = new ArrayDeque<String>();
        for (int pc = 0; pc < code.size(); pc++) {
            switch (code.get(pc)) {
                case ILOAD_0 -> stack.push("x");
                case ICONST_1 -> stack.push("1");
                case IADD -> {
                    var right = stack.pop();
                    var left = stack.pop();
                    stack.push("add(" + left + ", " + right + ")");
                }
                case IRETURN -> {
                    if (pc != code.size() - 1 || stack.size() != 1)
                        throw new IllegalArgumentException("Expected one final result");
                    return stack.pop();
                }
                default -> throw new UnsupportedOperationException(code.get(pc).name());
            }
        }
        throw new IllegalArgumentException("Missing IRETURN");
    }

    public static void main(String[] args) throws Exception {
        try (var self = OnePlusOne.class.getResourceAsStream("OnePlusOne.class")) {
            var method = ClassFile.of().parse(self.readAllBytes()).methods().stream()
                .filter(m -> m.methodName().equalsString("plusOne") && m.methodType().equalsString("(I)I"))
                .findFirst().orElseThrow();
            var code = method.code().orElseThrow().elementStream()
                .filter(Instruction.class::isInstance).map(Instruction.class::cast)
                .map(Instruction::opcode).toList();
            System.err.println("javac -> " + code);
            Files.writeString(Path.of(args[0]), """
                import std.forbidden.gc;
                summon_garbage_collector!();

                fn plus_one = x: i32 -> i32 { %s }
                fn program = () -> i32 { plus_one(1) }
                """.formatted(translate(code)));
            System.out.println(plusOne(1));
        }
    }
}
