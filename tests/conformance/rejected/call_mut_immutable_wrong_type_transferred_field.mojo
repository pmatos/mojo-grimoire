@fieldwise_init
struct A(Copyable):
    var n: Bool
    var l: List[Int]

def mu(mut a: Int):
    a += 1

def main():
    var x = A(True, [1])
    mu(x^.n)
