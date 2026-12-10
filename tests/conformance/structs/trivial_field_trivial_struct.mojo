@fieldwise_init
struct M(TrivialRegisterPassable):
    var x: Int

@fieldwise_init
struct R(TrivialRegisterPassable):
    var m: M
    var b: Bool

def main():
    var r = R(M(3), True)
    print(r.m.x)
