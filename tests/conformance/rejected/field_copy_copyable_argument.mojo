@fieldwise_init
struct S(Copyable):
    var copy: Int

def main():
    var s = S(1)
    var t = s.copy(1)
    print(t)
