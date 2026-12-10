@fieldwise_init
struct R(TrivialRegisterPassable):
    var m: M

@fieldwise_init
struct M(TrivialRegisterPassable):
    var x: Int

def main():
    var r = R(M(4))
    print(r.m.x)
