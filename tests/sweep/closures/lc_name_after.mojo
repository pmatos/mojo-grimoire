def main():
    var x = 3
    var xs = [3, 4]
    def f() {imm} -> Int:
        var ys = [x + 1 for x in xs]
        return ys[0] + x
    print(f())
