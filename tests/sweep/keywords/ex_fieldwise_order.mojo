@fieldwise_init
struct P:
    var x: Int
    var y: Int
    var z: Int


def e(n: Int) -> Int:
    print("e", n)
    return n


def main():
    var p = P(z=e(3), x=e(1), y=e(2))
    print(p.x, p.y, p.z)
