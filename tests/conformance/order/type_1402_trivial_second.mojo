@fieldwise_init
struct Pair(TrivialRegisterPassable):
    var a: Array[First, 2]
    var b: Array[Second, 2]

struct First(TrivialRegisterPassable):
    var i: Int

struct Second(TrivialRegisterPassable):
    var q: Missing

def main():
    print(1)
