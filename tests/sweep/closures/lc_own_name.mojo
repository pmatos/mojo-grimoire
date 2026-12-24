def main():
    var x = 10
    var xs = [1, 2, 3]
    def f() {imm xs} -> Int:
        var ys = [x * 2 for x in xs if x > 1]
        return ys[0]
    print(f(), x)
