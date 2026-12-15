struct R(Copyable):
    var v: V
    var copy: Int
def h():
    var b: Bool = 6
    print(b)
struct V(Nope, Copyable):
    var x: Int
def main():
    print(1)
