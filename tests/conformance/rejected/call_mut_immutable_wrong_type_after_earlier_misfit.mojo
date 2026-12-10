@fieldwise_init
struct A(Copyable):
    var n: Bool
    var l: List[Int]

def mu3(c: A, mut a: Int):
    a += 1

def g(b: Bool):
    mu3(3, b)

def main():
    g(True)
