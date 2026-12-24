def app[F: def(Int) -> Int](f: F, a: Int) -> Int:
    return f(a)
def main():
    var k = 4
    var ys = [app(lambda (a: Int) {imm} -> Int: a * k + x, x) for x in range(3)]
    for y in ys:
        print(y)
