def add(imm mut: Int, imm out: Int, imm deinit: Int, imm imm: Int, imm read: Int) -> Int:
    return mut + out + deinit + imm + read


def main():
    var g: def(imm mut: Int, imm out: Int, imm deinit: Int, imm imm: Int, imm read: Int) thin -> Int = add
    print(g(1, 2, 3, 4, 5))
