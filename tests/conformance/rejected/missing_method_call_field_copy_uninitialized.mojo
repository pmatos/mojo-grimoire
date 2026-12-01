@fieldwise_init
struct S(Movable):
    var copy: Int

def main():
    var s: S
    print(s.copy())
