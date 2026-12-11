@fieldwise_init
struct A(Copyable):
    var n: Bool
    var l: List[Int]

def mu2(mut a: Int, c: A):
    a += 1

def g(b: Bool):
    mu2(b, 3)

def main():
    g(True)
