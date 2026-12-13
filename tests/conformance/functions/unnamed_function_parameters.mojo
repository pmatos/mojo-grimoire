def add(x: Int, y: Int, z: Int, a: Int) -> Int:
    return x + y + z + a


def main():
    var g: def(mut: Int, var: Int, imm: Int, : Int) thin -> Int = add
    var x = 1
    print(g(x, 2, 3, 4))
