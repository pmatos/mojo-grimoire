@fieldwise_init
struct P(Copyable):
    var x: Int

    def m(self, s: String):
        print("S", s)

    def m(self, s: Int):
        print("I", s)

def main():
    var p = P(1)
    p.m("a")
