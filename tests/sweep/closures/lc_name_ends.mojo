def main():
    var xs = [3, 4]
    def f() {imm}:
        var ys = [x + 1 for x in xs]
        x = ys[1]
        print(x)
    f()
