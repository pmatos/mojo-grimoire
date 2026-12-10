@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
    def m(self, a: Int, a: Int) -> Bool:
        return True

def main():
    var s = S(1)
    ref r = s.m(1, 2) or zz
