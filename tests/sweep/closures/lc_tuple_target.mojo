def main():
    var ps = [(1, 2), (3, 4)]
    var a = 7
    def f() {imm} -> Int:
        var ys = [a * b for a, b in ps]
        return ys[1]
    print(f())
    print(a)
