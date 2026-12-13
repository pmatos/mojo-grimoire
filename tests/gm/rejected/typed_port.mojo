def open_port(number: Int):
    if number > 0:
        print("connecting", number)
    else:
        print("invalid port")


def main():
    var port: String = "8080"
    open_port(port)
