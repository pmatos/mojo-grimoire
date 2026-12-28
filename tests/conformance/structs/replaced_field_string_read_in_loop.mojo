@fieldwise_init
struct User(Movable):
    var name: String


@fieldwise_init
struct Session(Movable):
    var user: User


def main():
    var s = Session(User("first"))
    for i in range(2):
        print(i, s.user.name)
    s.user = User("second")
    print(s.user.name)
