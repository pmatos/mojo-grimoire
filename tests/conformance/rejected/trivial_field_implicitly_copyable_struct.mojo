@fieldwise_init
struct M(ImplicitlyCopyable):
    var x: Int

@fieldwise_init
struct R(TrivialRegisterPassable):
    var m: M

def main():
    print(1)
