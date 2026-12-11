@fieldwise_init
struct S(Copyable):
    var k: Int

    def m(self, a: Bool) -> Bool:
        return a

def main():
    var s = S(1)
    print(s.m([1, 2]))
