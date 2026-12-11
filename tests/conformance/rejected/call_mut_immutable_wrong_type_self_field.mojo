@fieldwise_init
struct A(Copyable):
    var n: Bool

    def m(self):
        mu(self.n)

def mu(mut a: Int):
    a += 1

def main():
    var a = A(True)
    a.m()
