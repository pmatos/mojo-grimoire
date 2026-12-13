def allowed(command: String) -> Bool:
    var key = command.lower()
    return key == "start" or key == "stop"


def main():
    var request: String = "Start"
    if allowed(request):
        print(request.upper())
    print(allowed("sToP"), allowed("pause"))
