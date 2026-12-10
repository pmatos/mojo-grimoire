@fieldwise_init
struct M(TrivialRegisterPassable):
    var x: Int

@fieldwise_init
struct R(TrivialRegisterPassable):
    var a: Array[M, 2]

def main():
    print(1)
