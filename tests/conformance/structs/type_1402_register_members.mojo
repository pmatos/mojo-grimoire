@fieldwise_init
struct Pair(RegisterPassable):
    var a: First
    var b: Second

struct First(RegisterPassable):
    var i: Int

struct Second(TrivialRegisterPassable):
    var i: Int

def main():
    print(1)
