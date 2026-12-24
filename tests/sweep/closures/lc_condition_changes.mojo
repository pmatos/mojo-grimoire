def main():
    var n = 0
    def f(a: Int) {mut n} -> Bool:
        n += a
        return a % 2 == 0
    var ys = [x for x in range(5) if f(x)]
    print(len(ys), n)
