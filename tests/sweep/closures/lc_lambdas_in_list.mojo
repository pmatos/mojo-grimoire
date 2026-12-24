def main():
    var k = 4
    var fs = [lambda (a: Int) {var k} -> Int: a * k for x in range(2)]
    for x in range(2):
        print(fs[x](x + 1))
