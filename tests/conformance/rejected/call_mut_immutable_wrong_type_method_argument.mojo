@fieldwise_init
struct A(Copyable):
    var n: Bool

    def mu(self, mut a: Int):
        a += 1

def g(b: Bool, s: A):
    s.mu(b)

def main():
    g(True, A(True))
