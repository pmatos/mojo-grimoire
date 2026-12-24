def main():
    var k = 4
    var ys = [(lambda (a: Int) {imm} -> Int: a * k + x)(x) for x in range(3)]
    for y in ys:
        print(y)
