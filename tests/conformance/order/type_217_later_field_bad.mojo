@fieldwise_init
struct R(TrivialRegisterPassable):
    var m: M

@fieldwise_init
struct M(TrivialRegisterPassable):
    var xs: List[Int]

def main():
    print(1)
