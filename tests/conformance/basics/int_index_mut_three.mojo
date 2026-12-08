def bump3(mut a: Int, mut b: Int, mut c: Int):
    a += 1
    b += 10
    c += 100


def main():
    var k = 7
    bump3(k[0], k[0], k[0])
    print(k)
