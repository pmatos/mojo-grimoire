def main():
    var x = 10
    var xs = [1, 2, 3]
    def f() {imm xs} -> Int:
        var ys = [y * x for y in xs]
        return ys[0]
    print(f(), x)
