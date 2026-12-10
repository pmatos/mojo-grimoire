@fieldwise_init
struct M:
    var x: Int

@fieldwise_init
struct R(TrivialRegisterPassable):
    var m: M

def main():
    print(1)
