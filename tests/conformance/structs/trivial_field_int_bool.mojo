@fieldwise_init
struct R(TrivialRegisterPassable):
    var x: Int
    var b: Bool

def main():
    var r = R(4, True)
    var s = r
    s.x = 5
    print(r.x, s.x, r.b)
