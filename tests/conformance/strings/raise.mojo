def main():
    var message = String(42)
    try:
        raise message
    except e:
        print(e, message)
    try:
        raise Error(String(message, True))
    except e:
        print(e)
